/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TSP.HeldKarp
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Bellman–Held–Karp dynamic programming for TSP

Checked standard-basis Word-RAM implementation and `O(n² · 2ⁿ)` running-time bound for the
Bellman–Held–Karp optimal traveling-salesman tour cost [Bellman1962] [HeldKarp1962]
(`Cslib.Algorithms.Lean.TSP.heldKarp`).

An instance `I : Instance` specifies `n` non-origin cities (`n + 1` total cities `Fin (n + 1)`) and
a pairwise distance function `I.dist : Fin (n + 1) → Fin (n + 1) → ℕ`, encoded in input memory as
`I.n` followed by the `(n + 1)²` row-major distance entries (`Instance.encode`). Without using the
multiplier instruction (`Basis.standard`), the fixed program `program` maintains row and bitmask
strides additively, fills the `2ⁿ × (n + 1)` subset-by-target table in increasing bitmask order,
and halts with `heldKarp I.dist` in at most `80 (n² · 2ⁿ + 1)` instructions at every fitting word
width `w` (`Instance.FitsWidth`). Every address calculation, bitmask test, memory read/write,
comparison, addition, loop branch/jump, and `halt` is charged.

## Main definitions

* `Cslib.Algorithms.WordRAM.HeldKarp.Instance`: `(n + 1) × (n + 1)` natural distance matrix, its
  flat word encoding `Instance.encode`, address bound `Instance.spaceBound`, maximum entry
  `Instance.maxEntry`, and width condition `Instance.FitsWidth`.
* `Cslib.Algorithms.WordRAM.HeldKarp.program`: uniform `Program .standard 18` computing optimal
  tour cost.

## Main results

* `Cslib.Algorithms.WordRAM.HeldKarp.Instance.FitsWidth.inputFits`,
  `Instance.inputAdmissible`: word-width fit implies `InputFits` and every instance admits a
  fitting width.
* `Cslib.Algorithms.WordRAM.HeldKarp.executes_program`, `computesInTime_program`,
  `uniformComputableInTime_heldKarp`: `program` computes `heldKarp I.dist` within
  `80 (n² · 2ⁿ + 1)` standard-basis instructions.
* `Cslib.Algorithms.WordRAM.HeldKarp.uniformComputableInO_heldKarp`: uniform `O(n² · 2ⁿ)`
  Word-RAM running time in `I.n`.

## References

* [R. Bellman, *Dynamic programming treatment of the travelling salesman problem*][Bellman1962]
* [M. Held and R. M. Karp, *A dynamic programming approach to sequencing
  problems*][HeldKarp1962]
-/

public section

namespace Cslib.Algorithms.WordRAM.HeldKarp

open Cslib.Algorithms.Lean.TSP
open Cslib.WordRAM

/-! ## Problem instances and word-width admissibility -/

/-- An `(n + 1)`-city traveling-salesman distance matrix over `ℕ`. -/
structure Instance where
  /-- Number of non-origin cities (`n + 1` total cities `Fin (n + 1)`). -/
  n : ℕ
  /-- Pairwise distances between cities in `Fin (n + 1)`. -/
  dist : Fin (n + 1) → Fin (n + 1) → ℕ

namespace Instance

/-- Flat input word encoding `[n, d(0,0), …, d(0,n), …, d(n,0), …, d(n,n)]`. -/
@[expose] def encode (I : Instance) : List ℕ :=
  I.n :: (List.finRange (I.n + 1)).flatMap fun i =>
    (List.finRange (I.n + 1)).map fun j => I.dist i j

/-- Address bound covering the input header, `(n + 1)²` distance entries, and the `2ⁿ × (n + 1)`
dynamic-programming table. -/
@[expose] def spaceBound (I : Instance) : ℕ :=
  3 + (I.n + 1) * (I.n + 1) + 2 ^ I.n * (I.n + 1)

/-- Largest single-edge distance in `I.dist`. -/
@[expose] def maxEntry (I : Instance) : ℕ :=
  Finset.univ.sup fun p : Fin (I.n + 1) × Fin (I.n + 1) => I.dist p.1 p.2

/-- Word width `w` fits all table addresses/strides and all `(n + 1)`-step tour costs. -/
@[expose] def FitsWidth (I : Instance) (w : ℕ) : Prop :=
  Fits w I.spaceBound ∧ Fits w ((I.n + 1) * I.maxEntry)

theorem dist_le_maxEntry (I : Instance) (i j : Fin (I.n + 1)) :
    I.dist i j ≤ I.maxEntry :=
  Finset.le_sup (f := fun p : Fin (I.n + 1) × Fin (I.n + 1) => I.dist p.1 p.2)
    (Finset.mem_univ (i, j))

theorem encode_length (I : Instance) :
    I.encode.length = 1 + (I.n + 1) * (I.n + 1) := by
  simp [encode, List.length_flatMap, Nat.add_comm]

private theorem init_mem_dist {r : ℕ} (I : Instance) (i j : Fin (I.n + 1)) :
    (Data.init I.encode : Data r).mem (2 + i.val * (I.n + 1) + j.val) = I.dist i j := by
  simpa [encode, Nat.add_assoc] using Data.init_mem_flatMap_finRange (r := r) [I.n] I.dist i j

private theorem init_mem_n {r : ℕ} (I : Instance) :
    (Data.init I.encode : Data r).mem 1 = I.n := by
  rw [Data.init_mem_succ, encode, List.getD_cons_zero]

theorem FitsWidth.inputFits {I : Instance} {w : ℕ} (h : I.FitsWidth w) :
    InputFits w I.encode := by
  have h1 : Fits w (3 + (I.n + 1) * (I.n + 1) + 2 ^ I.n * (I.n + 1)) := h.1
  have hmul : I.n + 1 ≤ 2 ^ I.n * (I.n + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  refine InputFits.flatMap_finRange [I.n] I.dist
    (h1.of_le (show 1 + (I.n + 1) * (I.n + 1) ≤ _ from by omega))
    (fun _ hv => (List.mem_singleton.mp hv) ▸ h1.of_le (by omega))
    fun i j =>
      h.2.of_le ((I.dist_le_maxEntry i j).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem inputAdmissible : InputAdmissible (fun _ => Instance.encode) Instance.FitsWidth := by
  intro I
  let w := I.spaceBound + (I.n + 1) * I.maxEntry
  have hw : I.FitsWidth w :=
    ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self,
     Nat.lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self⟩
  exact ⟨w, hw, hw.inputFits⟩

end Instance

/-! ## Subset bitmasks and walk-cost bounds -/

/-- The subset of `Fin n` encoded by the low `n` bits of `mask`. -/
private def maskSet (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => mask.testBit i.val

private theorem mem_maskSet {n mask : ℕ} {i : Fin n} :
    i ∈ maskSet n mask ↔ mask.testBit i.val = true := by
  simp [maskSet]

private theorem maskSet_zero (n : ℕ) : maskSet n 0 = ∅ := by
  ext i
  simp [maskSet]

private theorem maskSet_two_pow_sub_one (n : ℕ) : maskSet n (2 ^ n - 1) = Finset.univ := by
  ext i
  simp [maskSet, Nat.testBit_two_pow_sub_one]

private theorem exists_bit_of_pos_lt {n mask : ℕ} (hpos : 0 < mask) (hlt : mask < 2 ^ n) :
    ∃ i : Fin n, mask.testBit i.val = true := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hpos.ne'
  refine ⟨⟨i, ?_⟩, hi⟩
  by_contra h
  simp [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))] at hi

private theorem maskSet_sub_two_pow {n mask : ℕ} {i : Fin n} (h : mask.testBit i.val = true) :
    maskSet n (mask - 2 ^ i.val) = (maskSet n mask).erase i := by
  ext j
  simp [mem_maskSet, Nat.testBit_sub_two_pow h, Fin.val_ne_iff, and_comm]

private theorem walkCost_le_mul_maxEntry (I : Instance) (a : Fin (I.n + 1))
    (L : List (Fin (I.n + 1))) (b : Fin (I.n + 1)) :
    walkCost I.dist a L b ≤ (L.length + 1) * I.maxEntry := by
  induction L generalizing a with
  | nil =>
    simpa [walkCost] using I.dist_le_maxEntry a b
  | cons x L ih =>
    simp only [walkCost, List.length_cons]
    nlinarith [I.dist_le_maxEntry a x, ih x]

private theorem isLeast_walkCosts_le (I : Instance) {S : Finset (Fin I.n)} {t : Fin (I.n + 1)}
    {v : ℕ} (hv : IsLeast (walkCosts I.dist S t) v) :
    v ≤ (S.card + 1) * I.maxEntry := by
  obtain ⟨⟨L, hnd, rfl, rfl⟩, -⟩ := hv
  simpa [List.toFinset_card_of_nodup hnd] using walkCost_le_mul_maxEntry I 0 (L.map Fin.succ) t

/-! ## Structured Word-RAM program -/

private abbrev rZero : Fin 18 := 0
private abbrev rOne : Fin 18 := 1
private abbrev rn : Fin 18 := 2
private abbrev rN : Fin 18 := 3
private abbrev rDistBase : Fin 18 := 4
private abbrev rDpBase : Fin 18 := 5
private abbrev rPowN : Fin 18 := 6
private abbrev rMask : Fin 18 := 7
private abbrev rMaskBase : Fin 18 := 8
private abbrev rT : Fin 18 := 9
private abbrev rI : Fin 18 := 10
private abbrev rBit : Fin 18 := 11
private abbrev rBitStride : Fin 18 := 12
private abbrev rRowDist : Fin 18 := 13
private abbrev rHasBest : Fin 18 := 14
private abbrev rBest : Fin 18 := 15
private abbrev rTmp0 : Fin 18 := 16
private abbrev rTmp1 : Fin 18 := 17

private def dpBaseStep : Code .standard 18 :=
  ram[ rDpBase ← rDpBase + rN; rT ← rT + rOne ]

private def powNStep : Code .standard 18 :=
  ram[ rPowN ← rPowN + rPowN; rI ← rI + rOne ]

private def baseMaskStep : Code .standard 18 :=
  ram[
    rTmp0 ← rDistBase + rT;
    rTmp1 ← *rTmp0;
    rTmp0 ← rDpBase + rT;
    *rTmp0 ← rTmp1;
    rT ← rT + rOne ]

private def relaxLoad : Code .standard 18 :=
  ram[
    rTmp0 ← rMaskBase - rBitStride;
    rTmp0 ← rTmp0 + rI;
    rTmp0 ← rTmp0 + rOne;
    rTmp0 ← *rTmp0;
    rTmp1 ← rRowDist + rT;
    rTmp1 ← *rTmp1;
    rTmp0 ← rTmp0 + rTmp1 ]

private def relaxUpd : Code .standard 18 :=
  .branch (.eq rHasBest rZero)
    (ram[ rBest ← rTmp0; rHasBest ← #1 ])
    (.branch (.lt rTmp0 rBest)
      (ram[ rBest ← rTmp0 ])
      .skip)

private def relaxThen : Code .standard 18 :=
  .seq relaxLoad relaxUpd

private def innerBitPre : Code .standard 18 :=
  ram[ rTmp0 ← rMask &&& rBit ]

private def innerBitPost : Code .standard 18 :=
  ram[
    rBit ← rBit + rBit;
    rBitStride ← rBitStride + rBitStride;
    rRowDist ← rRowDist + rN;
    rI ← rI + rOne ]

private def innerBitStep : Code .standard 18 :=
  .seq innerBitPre (.seq (.branch (.lt rZero rTmp0) relaxThen .skip) innerBitPost)

private def targetInit : Code .standard 18 :=
  ram[
    rHasBest ← #0;
    rBest ← #0;
    rI ← #0;
    rBit ← #1;
    rBitStride ← rN;
    rRowDist ← rDistBase + rN ]

private def targetStore : Code .standard 18 :=
  ram[
    rTmp0 ← rMaskBase + rT;
    *rTmp0 ← rBest;
    rT ← rT + rOne ]

private def targetStep : Code .standard 18 :=
  .seq targetInit (.seq (.loop (.lt rI rn) innerBitStep) targetStore)

private def maskZeroT : Code .standard 18 :=
  ram[ rT ← #0 ]

private def maskInc : Code .standard 18 :=
  ram[ rMask ← rMask + rOne; rMaskBase ← rMaskBase + rN ]

private def maskStep : Code .standard 18 :=
  .seq maskZeroT (.seq (.loop (.lt rT rN) targetStep) maskInc)

private def setupInit : Code .standard 18 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rn ← *rOne;
    rN ← rn + rOne;
    rDistBase ← #2;
    rDpBase ← #2;
    rT ← #0 ]

private def setupPowInit : Code .standard 18 :=
  ram[ rPowN ← #1; rI ← #0 ]

private def setupMaskInit : Code .standard 18 :=
  ram[ rMask ← #1; rMaskBase ← rDpBase + rN ]

private def setupCode : Code .standard 18 :=
  .seq setupInit
    (.seq (.loop (.lt rT rN) dpBaseStep)
      (.seq setupPowInit
        (.seq (.loop (.lt rI rn) powNStep)
          (.seq maskZeroT
            (.seq (.loop (.lt rT rN) baseMaskStep) setupMaskInit)))))

private def finalReadCode : Code .standard 18 :=
  ram[ rTmp0 ← rMaskBase - rN; rBest ← *rTmp0 ]

private def heldKarpCode : Code .standard 18 :=
  .seq setupCode (.seq (.loop (.lt rMask rPowN) maskStep) finalReadCode)

/-- Uniform standard-basis Word-RAM program computing `heldKarp I.dist`. -/
def program : Program .standard 18 :=
  heldKarpCode.program rBest

/-! ## Symbolic execution and loop invariants -/

private structure FixedRegs (I : Instance) (s : Data 18) : Prop where
  zero : s.regs rZero = 0
  one : s.regs rOne = 1
  n_eq : s.regs rn = I.n
  N_eq : s.regs rN = I.n + 1
  distB : s.regs rDistBase = 2
  dpB : s.regs rDpBase = 2 + (I.n + 1) * (I.n + 1)
  powN : s.regs rPowN = 2 ^ I.n

private def DistIntact (I : Instance) (mem : ℕ → ℕ) : Prop :=
  ∀ i j : Fin (I.n + 1), mem (2 + i.val * (I.n + 1) + j.val) = I.dist i j

private theorem DistIntact.update_of_ge {I : Instance} {mem : ℕ → ℕ}
    (h : DistIntact I mem) {a v : ℕ} (ha : 2 + (I.n + 1) * (I.n + 1) ≤ a) :
    DistIntact I (Function.update mem a v) := fun i j => by
  rw [Function.update_of_ne (by nlinarith only [ha, i.isLt, j.isLt])]
  exact h i j

private def TableInv (I : Instance) (maskBound : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ m < maskBound, ∀ t : Fin (I.n + 1),
    IsLeast (walkCosts I.dist (maskSet I.n m) t)
      (mem (2 + (I.n + 1) * (I.n + 1) + m * (I.n + 1) + t.val))

private theorem exec_setup {w : ℕ} (I : Instance) (hwS : Fits w I.spaceBound) :
    ∃ s, ExecWithin w setupCode (.init I.encode) s (15 * I.n + 30) ∧
      FixedRegs I s ∧
      DistIntact I s.mem ∧
      TableInv I 1 s.mem ∧
      s.regs rMask = 1 ∧
      s.regs rMaskBase = 2 + (I.n + 1) * (I.n + 1) + (I.n + 1) := by
  let dp0 := 2 + (I.n + 1) * (I.n + 1)
  have hn_mem := I.init_mem_n (r := 18)
  have hpow1 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hsq : I.n + 1 ≤ (I.n + 1) * (I.n + 1) := Nat.le_mul_self _
  have hmul : I.n + 1 ≤ 2 ^ I.n * (I.n + 1) := Nat.le_mul_of_pos_left _ hpow1
  have hpow_mul : 2 ^ I.n ≤ 2 ^ I.n * (I.n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [Instance.spaceBound] at hwS
  refine WP.exists_execWithin ?_
  wram_exec * [setupCode, setupInit, hn_mem]
  refine WP.loop_count (N := I.n + 1) (T := 2)
    (fun k y => y.mem = (Data.init I.encode : Data 18).mem ∧ y.regs rDpBase = 2 + k * (I.n + 1))
    (by decide) (by regs_frame) (by wram_simp) ⟨rfl, by wram_simp [Nat.zero_mul]⟩ ?_ ?_
  · intro k hk v m hidx ⟨hm, hdp⟩
    wram_simp [Data.havoc_mem] at hidx hm hdp
    have hdp_eq : 2 + k * (I.n + 1) + (I.n + 1) = 2 + (k + 1) * (I.n + 1) := by ring
    have hdp_le : 2 + (k + 1) * (I.n + 1) ≤ dp0 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 2
    wram_exec * [dpBaseStep, hidx, hdp, hdp_eq]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp⟩
  · intro v₁ m₁ _ ⟨hm₁, hdp₁⟩
    wram_simp [Data.havoc_mem] at hm₁ hdp₁
    wram_exec * [setupPowInit]
    refine WP.loop_count (N := I.n) (T := 2)
      (fun k y => y.mem = (Data.init I.encode : Data 18).mem ∧ y.regs rPowN = 2 ^ k)
      (by decide) (by regs_frame) (by wram_simp [Nat.zero_le])
      ⟨by wram_simp [hm₁], by wram_simp [Nat.pow_zero]⟩ ?_ ?_
    · intro k hk v m hidx ⟨hm, hpow⟩
      wram_simp [Data.havoc_mem] at hidx hm hpow
      have hp_eq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
      have hp : 2 ^ (k + 1) ≤ 2 ^ I.n := Nat.pow_le_pow_right two_pos hk
      wram_exec * [powNStep, hidx, hpow, hp_eq]
      exact ⟨by wram_simp, by wram_simp [hm], by wram_simp⟩
    · intro v₂ m₂ _ ⟨hm₂, hpow₂⟩
      wram_simp [Data.havoc_mem] at hm₂ hpow₂
      wram_exec * [maskZeroT]
      refine WP.loop_count (N := I.n + 1) (T := 5)
        (fun k y => DistIntact I y.mem ∧
          ∀ j < k, ∀ (hj : j < I.n + 1), y.mem (dp0 + j) = I.dist 0 ⟨j, hj⟩)
        (by decide) (by regs_frame) (by wram_simp)
        ⟨fun i j => by wram_simp [hm₂, I.init_mem_dist], fun _ hj => by wram_simp at hj⟩ ?_ ?_
      · intro k hk v m hidx ⟨hdist, hwr⟩
        wram_simp [Data.havoc_mem] at hidx hdist hwr
        have hsrc : m (2 + k) = I.dist 0 ⟨k, hk⟩ := by simpa using hdist 0 ⟨k, hk⟩
        wram_exec * [baseMaskStep, hidx, hdp₁, hsrc]
        refine ⟨by wram_simp, ?_, fun j hj hjlt => ?_⟩
        · wram_simp [Data.write_mem]
          exact hdist.update_of_ge (by omega)
        · wram_simp [Data.write_mem, dp0]
          by_cases hjeq : j = k
          · subst hjeq
            simp
          · rw [Function.update_of_ne (by omega)]
            exact hwr j (by omega) hjlt
      · intro v₃ m₃ _ ⟨hdist, hwr⟩
        wram_simp [Data.havoc_mem] at hdist hwr
        wram_exec * [setupMaskInit, hdp₁]
        refine ⟨by regs_frame, by wram_simp [hdist], fun m hm t => ?_,
          by regs_frame, by regs_frame⟩
        obtain rfl : m = 0 := by omega
        wram_simp
        simpa [dp0, hwr t.val t.isLt t.isLt, maskSet_zero] using isLeast_walkCosts_empty I.dist t

private def PrefixSet (I : Instance) (mask k : ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun i => i.val < k ∧ mask.testBit i.val = true

private theorem prefixSet_zero (I : Instance) (mask : ℕ) : PrefixSet I mask 0 = ∅ := by
  simp [PrefixSet]

private theorem prefixSet_full (I : Instance) (mask : ℕ) :
    PrefixSet I mask I.n = maskSet I.n mask := by
  ext i
  simp [PrefixSet, maskSet]

private theorem fit_table_cell {w : ℕ} {I : Instance} (hwS : Fits w I.spaceBound)
    {mask t : ℕ} (hm : mask < 2 ^ I.n) (ht : t < I.n + 1) :
    Fits w (2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1) + t) := by
  have h1 : mask + 1 ≤ 2 ^ I.n := hm
  exact hwS.of_le (by rw [Instance.spaceBound]; nlinarith)

private theorem prefixSet_succ (I : Instance) (mask : ℕ) {k : ℕ} (hk : k < I.n) :
    PrefixSet I mask (k + 1) =
      if mask.testBit k then insert ⟨k, hk⟩ (PrefixSet I mask k) else PrefixSet I mask k := by
  ext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    split_ifs <;> simp_all [PrefixSet]
  · have hjk : j.val ≠ k := fun h => hj (Fin.ext h)
    have : j.val ≤ k ↔ j.val < k := by omega
    split_ifs <;> simp [PrefixSet, this, hj]

/-- The cost of a walk to `t` whose last stop before `t` is `j.succ`, read from the table row of
`mask` without bit `j`. -/
private def cand (I : Instance) (mask : ℕ) (t : Fin (I.n + 1)) (mem : ℕ → ℕ) (j : Fin I.n) : ℕ :=
  mem (2 + (I.n + 1) * (I.n + 1) + (mask - 2 ^ j.val) * (I.n + 1) + (j.val + 1)) + I.dist j.succ t

/-- `hasBest` and `best` after scanning `S`: whether a candidate has been seen, and the least
candidate `f j` over `j ∈ S`. -/
private structure BestInv {α : Type} (S : Finset α) (f : α → ℕ) (hasBest best : ℕ) : Prop where
  hasBest_eq : hasBest = if S.Nonempty then 1 else 0
  le : ∀ j ∈ S, best ≤ f j
  eq : S.Nonempty → ∃ j ∈ S, best = f j

/-- The first candidate seen becomes the best one. -/
private theorem BestInv.insert_first {α : Type} [DecidableEq α] {S : Finset α} {f : α → ℕ}
    {hb b : ℕ} (h : BestInv S f hb b) (h0 : hb = 0) (j : α) :
    BestInv (insert j S) f 1 (f j) := by
  have hS : ¬S.Nonempty := fun hS => by simpa [hS, h0] using h.hasBest_eq
  obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
  exact ⟨by simp, by simp, fun _ => ⟨j, by simp, rfl⟩⟩

/-- A later candidate `f j` replaces the best value `b` by a value `b'` that is one of them and at
most both. -/
private theorem BestInv.insert_of_ne {α : Type} [DecidableEq α] {S : Finset α} {f : α → ℕ}
    {hb b b' : ℕ} (h : BestInv S f hb b) (h0 : hb ≠ 0) {j : α} (hj : b' ≤ f j) (hb' : b' ≤ b)
    (hmem : b' = f j ∨ b' = b) : BestInv (insert j S) f hb b' := by
  have hS : S.Nonempty := by by_contra hS; simp [h.hasBest_eq, hS] at h0
  refine ⟨by simp [h.hasBest_eq, hS], fun i hi => ?_, fun _ => ?_⟩
  · rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hj, hb'.trans (h.le i hi)]
  · rcases hmem with rfl | rfl
    exacts [⟨j, by simp, rfl⟩, (h.eq hS).imp fun i hi => ⟨Finset.mem_insert_of_mem hi.1, hi.2⟩]

/-- The per-bit stride and distance-row registers updated by `innerBitStep`. -/
private structure BitRegs (I : Instance) (k : ℕ) (s : Data 18) : Prop where
  bit_eq : s.regs rBit = 2 ^ k
  bitStride_eq : s.regs rBitStride = 2 ^ k * (I.n + 1)
  rowDist_eq : s.regs rRowDist = 2 + (k + 1) * (I.n + 1)

private theorem exec_innerBitStep {w : ℕ} (I : Instance) (hw : I.FitsWidth w)
    {mask : ℕ} (hmask_lt : mask < 2 ^ I.n) (t : Fin (I.n + 1)) (s : Data 18)
    (hfix : FixedRegs I s) (hdist : DistIntact I s.mem) (htab : TableInv I mask s.mem)
    (hm : s.regs rMask = mask)
    (hmb : s.regs rMaskBase = 2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1))
    (ht : s.regs rT = t.val)
    {k : ℕ} (hk : k < I.n) (hs : BitRegs I k s) (hi : s.regs rI = k)
    (hbest : BestInv (PrefixSet I mask k) (cand I mask t s.mem) (s.regs rHasBest) (s.regs rBest)) :
    ∃ z, ExecWithin w innerBitStep s z 20 ∧ z.mem = s.mem ∧
      BitRegs I (k + 1) z ∧ z.regs rI = k + 1 ∧
      BestInv (PrefixSet I mask (k + 1)) (cand I mask t s.mem) (z.regs rHasBest)
        (z.regs rBest) := by
  have hwS := hw.1
  have hpow_le : 2 ^ (k + 1) ≤ 2 ^ I.n := Nat.pow_le_pow_right two_pos hk
  have hsq : I.n + 1 ≤ (I.n + 1) * (I.n + 1) := Nat.le_mul_self _
  have hpow_mul : 2 ^ I.n ≤ 2 ^ I.n * (I.n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hbs_le : 2 ^ (k + 1) * (I.n + 1) ≤ 2 ^ I.n * (I.n + 1) := Nat.mul_le_mul_right _ hpow_le
  have hrow : (k + 2) * (I.n + 1) ≤ (I.n + 1) * (I.n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcell := fit_table_cell hwS (t := k + 1)
    (lt_of_le_of_lt (Nat.sub_le mask (2 ^ k)) hmask_lt) (by omega)
  simp only [Instance.spaceBound] at hwS
  have hpow2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
  have hbs2 : 2 ^ k * (I.n + 1) + 2 ^ k * (I.n + 1) = 2 ^ (k + 1) * (I.n + 1) := by ring
  have hrd2 : 2 + (k + 1) * (I.n + 1) + (I.n + 1) = 2 + (k + 2) * (I.n + 1) := by ring
  rw [prefixSet_succ I mask hk]
  unfold innerBitStep innerBitPre innerBitPost relaxThen relaxLoad relaxUpd
  rcases Bool.eq_false_or_eq_true (mask.testBit k) with hbit | hbit
  · simp only [hbit, ↓reduceIte]
    have hbit_le : 2 ^ k ≤ mask := Nat.ge_two_pow_of_testBit hbit
    have hand : mask &&& 2 ^ k = 2 ^ k := by simp [Nat.and_two_pow, hbit]
    have hcand_le : cand I mask t s.mem ⟨k, hk⟩ ≤ (I.n + 1) * I.maxEntry := by
      have hcard : (maskSet I.n (mask - 2 ^ k)).card + 1 ≤ I.n := by
        simpa only [maskSet_sub_two_pow (i := ⟨k, hk⟩) hbit, Fintype.card_fin,
          Nat.add_one_le_iff] using
          (Finset.card_lt_iff_ne_univ ((maskSet I.n mask).erase ⟨k, hk⟩)).2 fun h =>
            Finset.notMem_erase (⟨k, hk⟩ : Fin I.n) _ (h ▸ Finset.mem_univ _)
      have h1 := (isLeast_walkCosts_le I (htab (mask - 2 ^ k)
        (by have := Nat.two_pow_pos k; omega) (Fin.succ ⟨k, hk⟩))).trans
          (Nat.mul_le_mul_right _ hcard)
      have h2 := I.dist_le_maxEntry (Fin.succ ⟨k, hk⟩) t
      simp only [cand, Fin.val_succ] at h1 ⊢
      nlinarith only [h1, h2]
    have hsub : 2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1) - 2 ^ k * (I.n + 1) =
        2 + (I.n + 1) * (I.n + 1) + (mask - 2 ^ k) * (I.n + 1) := by
      have := Nat.mul_le_mul_right (I.n + 1) hbit_le
      rw [Nat.sub_mul]
      omega
    have hval : s.mem (2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1) - 2 ^ k * (I.n + 1) + k + 1) +
        s.mem (2 + (k + 1) * (I.n + 1) + t) = cand I mask t s.mem ⟨k, hk⟩ := by
      rw [hsub, Nat.add_assoc _ k 1]
      exact congrArg₂ (· + ·) rfl (hdist (Fin.succ ⟨k, hk⟩) t)
    have hfit_cand : Fits w (cand I mask t s.mem ⟨k, hk⟩) := hw.2.of_le hcand_le
    wram_exec * [hand, Nat.two_pow_pos k, hval, hpow2, hbs2, hrd2]
    all_goals
      refine ⟨by wram_simp, by regs_frame, by wram_simp, ?_⟩
      wram_simp
    · exact hbest.insert_first (hbest.hasBest_eq.trans hc) _
    · exact hbest.insert_of_ne (by rwa [hbest.hasBest_eq]) le_rfl hc.le (.inl rfl)
    · exact hbest.insert_of_ne (by rwa [hbest.hasBest_eq]) (not_lt.1 hc) le_rfl (.inr rfl)
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    have hand : mask &&& 2 ^ k = 0 := by simp [Nat.and_two_pow, hbit]
    wram_exec * [hand, hpow2, hbs2, hrd2]
    exact ⟨by wram_simp, by regs_frame, by wram_simp, by wram_simp [hbest]⟩

private theorem exec_targetStep {w : ℕ} (I : Instance) (hw : I.FitsWidth w)
    {mask : ℕ} (hm_pos : 0 < mask) (hlt : mask < 2 ^ I.n)
    (st : Data 18) (hst_fix : FixedRegs I st) (hst_dist : DistIntact I st.mem)
    (hst_tab : TableInv I mask st.mem)
    (hst_m : st.regs rMask = mask)
    (hst_mb : st.regs rMaskBase = 2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1))
    {tIdx : ℕ} (ht_eq : st.regs rT = tIdx) (ht_lt : tIdx < I.n + 1) :
    ∃ u2, ExecWithin w targetStep st u2 (22 * I.n + 11) ∧
      u2.regs rT = tIdx + 1 ∧
      ∃ v, u2.mem =
          Function.update st.mem (2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1) + tIdx) v ∧
        IsLeast (walkCosts I.dist (maskSet I.n mask) ⟨tIdx, ht_lt⟩) v := by
  have hwS := hw.1
  let dp0 := 2 + (I.n + 1) * (I.n + 1)
  let tFin : Fin (I.n + 1) := ⟨tIdx, ht_lt⟩
  have hpow1 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  have hsq : I.n + 1 ≤ (I.n + 1) * (I.n + 1) := Nat.le_mul_self _
  have hfit_addr : Fits w (dp0 + mask * (I.n + 1) + tIdx) := fit_table_cell hwS hlt ht_lt
  simp only [Instance.spaceBound] at hwS
  refine WP.exists_execWithin ?_
  wram_exec * [targetStep, targetInit]
  refine WP.loop_count (N := I.n) (T := 20)
    (fun k u => u.mem = st.mem ∧ BitRegs I k u ∧
      BestInv (PrefixSet I mask k) (cand I mask tFin st.mem) (u.regs rHasBest) (u.regs rBest))
    (by decide) (by regs_frame) (by wram_simp [Nat.zero_le]) ?_ ?_ ?_
  · refine ⟨rfl,
      ⟨by wram_simp [Nat.pow_zero], by wram_simp [Nat.pow_zero, Nat.one_mul],
        by wram_simp [Nat.one_mul]⟩, ?_⟩
    wram_simp [prefixSet_zero]
    exact ⟨by simp, by simp, by simp⟩
  · intro k hk v m hidx ⟨hmu, hs, hinv⟩
    wram_call (exec_innerBitStep I hw hlt tFin _ (by regs_frame) (hmu ▸ hst_dist)
      (hmu ▸ hst_tab) (by regs_frame) (by regs_frame) (by regs_frame) hk hs hidx (hmu ▸ hinv))
      framed with v' m' ⟨hmu', hs', hi', hinv'⟩
    wram_simp [Data.havoc_mem] at hmu
    exact ⟨hi', hmu'.trans hmu, hs', hmu ▸ hinv'⟩
  · intro v m _ ⟨hmu, _, hinv⟩
    wram_simp [Data.havoc_mem] at hmu hinv
    rw [prefixSet_full] at hinv
    obtain ⟨i₀, hi₀⟩ := exists_bit_of_pos_lt hm_pos hlt
    have hbest_least : IsLeast (walkCosts I.dist (maskSet I.n mask) tFin) (v rBest) := by
      refine isLeast_walkCosts_of_forall
        (f := fun j => st.mem (dp0 + (mask - 2 ^ j.val) * (I.n + 1) + (j.val + 1)))
        (fun j hj => ?_) hinv.le (hinv.eq ⟨i₀, mem_maskSet.2 hi₀⟩)
      have hj_bit := mem_maskSet.1 hj
      have hge := Nat.ge_two_pow_of_testBit hj_bit
      have hpos := Nat.two_pow_pos j.val
      rw [← maskSet_sub_two_pow hj_bit]
      exact hst_tab (mask - 2 ^ j.val) (by omega) j.succ
    wram_exec * [targetStore, hmu]
    exact ⟨by wram_simp *, v rBest, by wram_simp [Data.write_mem, hmu], hbest_least⟩

private theorem exec_maskStep {w : ℕ} (I : Instance) (hw : I.FitsWidth w)
    {mask : ℕ} (hm_pos : 0 < mask) (hlt : mask < 2 ^ I.n)
    (y : Data 18) (hyfix : FixedRegs I y) (hydist : DistIntact I y.mem)
    (hytab : TableInv I mask y.mem)
    (hym : y.regs rMask = mask)
    (hymb : y.regs rMaskBase = 2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1)) :
    ∃ y3, ExecWithin w maskStep y y3 ((I.n + 1) * (22 * I.n + 13) + 5) ∧
      DistIntact I y3.mem ∧
      TableInv I (mask + 1) y3.mem ∧
      y3.regs rMaskBase = 2 + (I.n + 1) * (I.n + 1) + (mask + 1) * (I.n + 1) ∧
      y3.regs rMask = mask + 1 := by
  let dp0 := 2 + (I.n + 1) * (I.n + 1)
  have hmb_next : 2 + (I.n + 1) * (I.n + 1) + mask * (I.n + 1) + (I.n + 1) =
      2 + (I.n + 1) * (I.n + 1) + (mask + 1) * (I.n + 1) := by ring
  have hpow_mul : 2 ^ I.n ≤ 2 ^ I.n * (I.n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hmask_mul : (mask + 1) * (I.n + 1) ≤ 2 ^ I.n * (I.n + 1) := Nat.mul_le_mul_right _ hlt
  have hwS := hw.1
  simp only [Instance.spaceBound] at hwS
  refine WP.exists_execWithin ?_
  wram_exec * [maskStep, maskZeroT]
  refine WP.loop_count (N := I.n + 1) (T := 22 * I.n + 11)
    (fun tIdx st => DistIntact I st.mem ∧ TableInv I mask st.mem ∧
      ∀ j < tIdx, ∀ (hj : j < I.n + 1),
        IsLeast (walkCosts I.dist (maskSet I.n mask) ⟨j, hj⟩)
          (st.mem (dp0 + mask * (I.n + 1) + j)))
    (by decide) (by regs_frame) (by wram_simp)
    ⟨hydist, hytab, fun _ hj => by wram_simp at hj⟩ ?_ ?_
  · intro tIdx ht_lt v m hidx ⟨hdist, htab, hcur⟩
    wram_call (exec_targetStep I hw hm_pos hlt _ (by regs_frame) hdist htab
      (by regs_frame) (by regs_frame) hidx ht_lt) framed with v' m' ⟨ht', val, hm', hleast⟩
    wram_simp [Data.havoc_mem] at hdist htab hcur hm'
    refine ⟨le_rfl, ht', hm' ▸ hdist.update_of_ge (by omega), fun k hk t' => ?_,
      fun j hj hjlt => ?_⟩
    · rw [hm', Function.update_of_ne (by nlinarith only [hk, t'.isLt])]
      exact htab k hk t'
    · rw [hm']
      by_cases hjeq : j = tIdx
      · subst hjeq
        simpa [dp0] using hleast
      · rw [Function.update_of_ne (by omega)]
        exact hcur j (by omega) hjlt
  · intro v m _ ⟨hdist, htab, hcur⟩
    wram_simp [Data.havoc_mem] at hdist htab hcur
    wram_exec * [maskInc, hmb_next]
    refine ⟨?_, by wram_simp [hdist], fun m' hm' t' => ?_, by wram_simp *, by wram_simp *⟩
    · wram_simp [Nat.add_assoc]
      omega
    · wram_simp
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hm') with hlt_m | rfl
      · exact htab m' hlt_m t'
      · exact hcur t'.val t'.isLt t'.isLt

private theorem exec_heldKarpCode {w : ℕ} (I : Instance) (hw : I.FitsWidth w) :
    ∃ z, ExecWithin w heldKarpCode (.init I.encode) z (80 * (I.n ^ 2 * 2 ^ I.n + 1) - 1) ∧
      z.regs rBest = heldKarp I.dist := by
  let dp0 := 2 + (I.n + 1) * (I.n + 1)
  refine WP.exists_execWithin ?_
  unfold heldKarpCode
  wram_call (exec_setup I hw.1) with s₀ ⟨hfix₀, hdist₀, htab₀, hmask₀, hmb₀⟩
  refine WP.seq ?_
  refine WP.loop_count (N := 2 ^ I.n) (T := (I.n + 1) * (22 * I.n + 13) + 5)
    (fun m s => 1 ≤ m ∧ DistIntact I s.mem ∧ TableInv I m s.mem ∧
      s.regs rMaskBase = dp0 + m * (I.n + 1))
    (by decide) (by regs_frame) (hmask₀ ▸ Nat.one_le_two_pow)
    ⟨by omega, hdist₀, hmask₀ ▸ htab₀, by simpa [dp0, hmask₀] using hmb₀⟩ ?_ ?_
  · intro mask hlt v m hidx ⟨hm_ge, hdist, htab, hmb⟩
    wram_call (exec_maskStep I hw (by omega) hlt _ (by regs_frame) hdist htab hidx hmb)
      framed with v' m' ⟨hdist', htab', hmb', hm'⟩
    exact ⟨le_rfl, hm', hdist', htab', hmb'⟩
  · intro v m _ ⟨_, _, htabf, hmbf⟩
    wram_simp [Data.havoc_mem] at htabf hmbf
    have hsub_final : dp0 + 2 ^ I.n * (I.n + 1) - (I.n + 1) =
        dp0 + (2 ^ I.n - 1) * (I.n + 1) := by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_assoc (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)]
    have hfinal_least := htabf (2 ^ I.n - 1) (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos) 0
    simp only [maskSet_two_pow_sub_one, Fin.val_zero, Nat.add_zero] at hfinal_least
    have hans_eq : m (dp0 + (2 ^ I.n - 1) * (I.n + 1)) = heldKarp I.dist :=
      hfinal_least.unique (isLeast_heldKarp I.dist)
    have hfit_final : Fits w (dp0 + (2 ^ I.n - 1) * (I.n + 1)) :=
      fit_table_cell hw.1 (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos) (Nat.succ_pos _)
    wram_exec * [finalReadCode, hmbf, hsub_final, hans_eq]
    refine ⟨?_, by wram_simp * [hsub_final, hans_eq]⟩
    rw [hmask₀]
    rcases Nat.eq_zero_or_pos I.n with hn0 | hn_pos
    · simp [hn0]
    · have h1 := Nat.mul_le_mul_left (2 ^ I.n - 1)
        (show (I.n + 1) * (22 * I.n + 13) + 5 + 2 ≤ 77 * I.n ^ 2 by nlinarith only [hn_pos])
      have h2 : (2 ^ I.n - 1) * (77 * I.n ^ 2) + 77 * I.n ^ 2 = 77 * (I.n ^ 2 * 2 ^ I.n) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel Nat.one_le_two_pow]
        ring
      have h3 : 15 * I.n + 34 ≤ 77 * I.n ^ 2 := by nlinarith only [hn_pos]
      exact Nat.le_sub_one_of_lt (by omega)

/-! ## Public running-time theorems -/

/-- `program` computes `heldKarp I.dist` in at most `80 (n² · 2ⁿ + 1)` standard-basis instructions
at every fitting word width. -/
theorem computesInTime_program :
    program.ComputesInTime (fun _ => Instance.encode)
      (fun I _ => 80 * (I.n ^ 2 * 2 ^ I.n + 1))
      Instance.FitsWidth (fun I => heldKarp I.dist) := by
  exact (heldKarpCode.computesInTime_program rBest
    (encode := fun _ => Instance.encode)
    (time := fun I _ => 80 * (I.n ^ 2 * 2 ^ I.n + 1) - 1)
    fun I w hw _ => exec_heldKarpCode I hw).mono
    (fun _ _ => by omega) (fun _ _ h => h)

/-- **Word-RAM Bellman–Held–Karp execution bound** [Bellman1962] [HeldKarp1962]. At every fitting
word width `w`, `program` halts on `State.init I.encode` with `heldKarp I.dist` within
`80 (n² · 2ⁿ + 1)` standard-basis instructions. -/
theorem executes_program {I : Instance} {w : ℕ} (hw : I.FitsWidth w) :
    ∃ m ≤ 80 * (I.n ^ 2 * 2 ^ I.n + 1),
      Executes w program (.init I.encode) (heldKarp I.dist) m :=
  (computesInTime_program I w hw hw.inputFits).imp fun _ ⟨hexec, hm⟩ => ⟨hm, hexec⟩

/-- Uniform standard-basis Word-RAM computability of Bellman–Held–Karp optimal tour cost in
`80 (n² · 2ⁿ + 1)` instructions. -/
theorem uniformComputableInTime_heldKarp :
    UniformComputableInTime .standard (fun I : Instance => heldKarp I.dist)
      (fun _ => Instance.encode)
      (fun I _ => 80 * (I.n ^ 2 * 2 ^ I.n + 1))
      Instance.FitsWidth :=
  ⟨18, program, computesInTime_program, Instance.inputAdmissible⟩

/-- Uniform `O(n² · 2ⁿ)` standard-basis Word-RAM running time for Bellman–Held–Karp optimal tour
cost in the number `I.n` of non-origin cities. -/
theorem uniformComputableInO_heldKarp :
    UniformComputableInO .standard (fun I : Instance => heldKarp I.dist)
      (fun _ => Instance.encode) Instance.n
      (fun n _ => n ^ 2 * 2 ^ n) Instance.FitsWidth := by
  refine ⟨fun I _ => 80 * (I.n ^ 2 * 2 ^ I.n + 1), uniformComputableInTime_heldKarp,
    160, 1, by omega, fun I _ hn _ => ?_⟩
  nlinarith [Nat.one_le_two_pow (n := I.n)]

end Cslib.Algorithms.WordRAM.HeldKarp
