/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Lookup
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Tactic.Fits

/-!
# Deterministic Word-RAM building blocks for FKS perfect hashing construction

This file implements the fixed exact-basis deterministic subroutines used by the randomized
Word-RAM Fredman–Komlós–Szemerédi (FKS) table builder ([FredmanKomlosSzemeredi1984],
[CLRS2009], Section 11.5) with Dietzfelbinger's 1-word multiply-shift family
[DietzfelbingerHagerupKatajainenPenttonen1997]:

* `clog2CapCode`: computes `M = min w₀ ⌈log₂ target⌉` and `2 ^ M` in `≤ 8 * M + 13` instructions.
* `countAndCheckCode`: counts top-level bucket sizes and checks `∑ b_j² ≤ 4 * n` in `O(m₀ + n)`
  instructions without overflowing `w` bits on large buckets (guarding `b_j² ≤ rem` via exact
  division `b_j ≤ rem / b_j`), using private multiply-shift, zero-fill, counting, and sum-of-squares
  helpers.
* `prefixSumsCode`, `scatterKeysCode`: computes bucket start offsets and scatters keys into
  contiguous bucket slices `scattered[starts[j] .. starts[j] + counts[j] - 1]` in `O(m₀ + n)`
  instructions.
* `secTryInsertCode`: zeroes a secondary block of width `2 ^ M_j`, attempts to insert bucket `j`'s
  keys as `x + 1`, and reports `bOk = 1` iff the secondary hash is injective on the bucket.

All subroutines operate on a single contiguous footprint `[outBase, outBase + buildSpace n)`
(`buildSpace n = 41 * n + 9` words: `28 * n + 6` for the output table plus `13 * n + 3` scratch
words) and leave memory outside their target slice untouched.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildSpace`, `rBuild`: linear total
  table-plus-workspace footprint (`41 * n + 9`) and builder register count (`26`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.clog2CapCode`, `countAndCheckCode`,
  `prefixSumsCode`, `scatterKeysCode`, `secTryInsertCode`: fixed exact-basis deterministic
  construction subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.clog2CapCode_execWithin`:
  exact execution spec for `clog2CapCode` (`M = min w₀ ⌈log₂ target⌉` and `2 ^ M`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.countAndCheckCode_execWithin`:
  exact bucket counting and overflow-safe `∑ b_j² ≤ 4 * n` verification in `O(m₀ + n)` steps.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.prefixSumsCode_execWithin`,
  `scatterKeysCode_execWithin`: exact prefix-sum and key-scattering correctness in `O(m₀ + n)`
  steps.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.secTryInsertCode_execWithin`:
  exact collision detection (`bOk = 1 ↔ InjOn`) and slot-word population in `O(2 ^ M_j + b_j)`
  steps.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  Section 11.5][CLRS2009]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen and M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
-/

public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Finset Cslib.WordRAM Cslib.Probability
open scoped Cslib.WordRAM

/-- Total contiguous words at `[outBase, outBase + buildSpace n)` used during FKS construction:
`spaceBound n = 28 * n + 6` for the final table plus `13 * n + 3` words of scratch workspace
(`counts`, `starts`, `cursor`, `scattered`). -/
@[expose, wram_arith] def buildSpace (n : ℕ) : ℕ :=
  41 * n + 9

/-- Number of registers used by the fixed FKS Word-RAM builder (`0..14` match `Lookup.Reg`). -/
abbrev rBuild : ℕ := 26

namespace BuildReg

/-- Output table base address (`0`, matching `Reg.regBase`). -/
abbrev bBase : Fin rBuild := 0
/-- Active key / scratch base address (`1`, matching `Reg.regKey`). -/
abbrev bKey : Fin rBuild := 1
/-- Status / acceptance flag (`2`, matching `Reg.regOut`). -/
abbrev bOk : Fin rBuild := 2
/-- Scratch workspace base address `outBase + spaceBound n` (`3`). -/
abbrev bWork : Fin rBuild := 3
/-- Constant `0` (`4`, matching `Reg.regZero`). -/
abbrev bZero : Fin rBuild := 4
/-- Constant `1` (`5`, matching `Reg.regOne`). -/
abbrev bOne : Fin rBuild := 5
/-- Constant `2` (`6`, matching `Reg.regTwo`). -/
abbrev bTwo : Fin rBuild := 6
/-- Constant `3` (`7`, matching `Reg.regThree`). -/
abbrev bThree : Fin rBuild := 7
/-- Universe bit-width `w₀` (`8`, matching `Reg.regW0`). -/
abbrev bW0 : Fin rBuild := 8
/-- Universe bitmask `2 ^ w₀ - 1` (`9`, matching `Reg.regMask`). -/
abbrev bMask : Fin rBuild := 9
/-- Memory address scratch (`10`, matching `Reg.regAddr`). -/
abbrev bAddr : Fin rBuild := 10
/-- Multiply-shift right-shift `w₀ - M` (`11`, matching `Reg.regShift`). -/
abbrev bShift : Fin rBuild := 11
/-- Active multiply-shift seed `b` (`12`, matching `Reg.regSeed`). -/
abbrev bSeed : Fin rBuild := 12
/-- Running secondary block relative offset (`13`, matching `Reg.regRelOff`). -/
abbrev bRelOff : Fin rBuild := 13
/-- Hash output / general arithmetic scratch (`14`, matching `Reg.regTmp`). -/
abbrev bTmp : Fin rBuild := 14
/-- Input key array base address `inBase` (`15`). -/
abbrev bIn : Fin rBuild := 15
/-- Input key count `n` (`16`). -/
abbrev bN : Fin rBuild := 16
/-- Maximum seed value `2 ^ (w₀ - 1) - 1` for `Code.rand` (`17`). -/
abbrev bSeedMax : Fin rBuild := 17
/-- Canonical top-level shift `M₀ = topBits w₀ n` (`18`). -/
abbrev bTopBits : Fin rBuild := 18
/-- Top-level bucket count `m₀ = 2 ^ M₀` (`19`). -/
abbrev bM0 : Fin rBuild := 19
/-- Bucket loop index `j` (`20`). -/
abbrev bJ : Fin rBuild := 20
/-- Inner element loop index `i` (`21`). -/
abbrev bI : Fin rBuild := 21
/-- Budget / bucket size `b_j` (`22`). -/
abbrev bTarget : Fin rBuild := 22
/-- Running prefix sum / bucket scattered slice start (`23`). -/
abbrev bStart : Fin rBuild := 23
/-- `clog2Cap` bit-width output `M_j` / cursor base (`24`). -/
abbrev bSecBits : Fin rBuild := 24
/-- `clog2Cap` power-of-two width output `2 ^ M_j` / scattered base (`25`). -/
abbrev bWidth : Fin rBuild := 25

end BuildReg

open BuildReg

/-! ### Combinatorial helpers -/

private theorem take_succ_filter_eq {α : Type*} (L : List α) (p : α → Bool) {i : ℕ}
    (hi : i < L.length) :
    (L.take (i + 1)).filter p =
      (L.take i).filter p ++ if p L[i] then [L[i]] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  cases hp : p L[i] <;> simp [hp]

private theorem nodup_length_filter_eq_card {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) (p : α → Bool) :
    (L.filter p).length = (L.toFinset.filter (fun x => p x = true)).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter p)]
  congr 1
  ext x
  simp

/-! ### Embedded 5-instruction multiply-shift hash (`mulShiftBuild`) -/

/-- Exact-basis 5-instruction multiply-shift hash in `Fin rBuild`, reusing `mulShiftInline` via
`Fin.castLE`. -/
private def mulShiftBuild : Code .exact rBuild :=
  mulShiftInline.rename (Fin.castLE (by decide : rLookup ≤ rBuild))

/-- Exact 5-instruction execution of `mulShiftBuild`, placing `multiplyShift w₀ M b x` in `bTmp`
while preserving all other registers and memory. -/
private theorem mulShiftBuild_exec {w₀ M w : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (b : Fin (2 ^ (w₀ - 1))) (x : Fin (2 ^ w₀)) {d : Data rBuild}
    (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hb : d.regs bSeed = b.val) (hx : d.regs bKey = x.val)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M) :
    ExecWithin w mulShiftBuild d (d.set bTmp (multiplyShift w₀ M b x)) 5 := by
  have hf : Function.Injective (Fin.castLE (by decide : rLookup ≤ rBuild)) := Fin.castLE_injective _
  have he := (mulShiftInline_exec (M := M) (d := d.comap (Fin.castLE (by decide))) hw₀ hw b x
    h1 h2 hb hx hmask hshift).rename hf
  rw [Data.extend_set hf, Data.extend_comap hf] at he
  exact he.within

private theorem mulShiftBuild_preserves {r : Fin rBuild} (h : r ≠ bTmp) :
    mulShiftBuild.Preserves r :=
  Code.preserves_rename_of_forall fun j hj => by
    have hne : j ≠ Reg.regTmp := fun h' => h (by subst h'; exact hj.symm)
    simp [mulShiftInline, Code.Preserves, Op.dest, Op.exactBin, hne.symm]

/-! ### Contiguous zero-fill (`zeroRangeCode`) -/

/-- Zero `d.regs bTmp` consecutive words starting at `d.regs bKey` in `≤ 5 * len + 3` instructions.
Writes only `bI`, `bAddr`, and memory in `[dst, dst + len)`. -/
private def zeroRangeCode : Code .exact rBuild :=
  ram_exact[
    bI ← #0;
    while bI < bTmp do [
      bAddr ← bKey + bI;
      *bAddr ← bZero;
      bI ← bI + bOne
    ]
  ]

/-- Exact execution and memory-frame preservation of `zeroRangeCode` (`≤ 5 * len + 3` instructions).
Unwritten registers (`r ≠ bI, bAddr`) are preserved via `ExecWithin.regs_eq`. -/
private theorem zeroRangeCode_execWithin {w dst len : ℕ} (hfit : Fits w (dst + len))
    {d : Data rBuild} (hdst : d.regs bKey = dst) (hlen : d.regs bTmp = len)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) :
    ∃ y, ExecWithin w zeroRangeCode d y (5 * len + 3) ∧
      (∀ a, dst ≤ a → a < dst + len → y.mem a = 0) ∧
      (∀ a, a < dst ∨ dst + len ≤ a → y.mem a = d.mem a) := by
  let I (k : ℕ) (u : Data rBuild) : Prop :=
    (∀ a, dst ≤ a → a < dst + k → u.mem a = 0) ∧
    (∀ a, a < dst ∨ dst + k ≤ a → u.mem a = d.mem a)
  refine WP.exists_execWithin ?_
  wram_exec [zeroRangeCode]
  refine WP.loop_count (N := len) (T := 3) I (by decide) (by wram_simp [hlen])
    (by wram_simp [Nat.zero_le])
    ⟨fun _ _ h => by wram_simp at h; omega, fun _ _ => rfl⟩ ?_ ?_
  · intro k hk v m hidx ⟨hzero, hframe⟩
    wram_simp [I, Data.havoc_mem] at hidx hzero hframe
    wram_exec [hidx, hdst, h0, h1]
    refine ⟨by wram_simp, fun a ha1 ha2 => ?_, fun a ha => ?_⟩
    · by_cases hcur : a = dst + k
      · subst hcur; wram_simp
      · wram_simp [hcur]; exact hzero a ha1 (by omega)
    · wram_simp [show a ≠ dst + k by omega]; exact hframe a (by omega)
  · intro v m _ hI
    wram_simp [I, Data.havoc_mem] at hI ⊢
    exact ⟨by omega, hI⟩

/-! ### Capped base-2 ceiling logarithm (`clog2CapCode`) -/

/-- Compute `M = min w₀ (Nat.clog 2 target)` in `bSecBits` and `2 ^ M` in `bWidth`, using `bOk`
as termination flag, in `≤ 8 * M + 13` instructions. Preserves all memory and all registers other
than `bSecBits`, `bWidth`, `bOk`. -/
def clog2CapCode : Code .exact rBuild :=
  .seq (ram_exact[bSecBits ← #0; bWidth ← #1; bOk ← #0])
    (ram_exact[
      while bOk = bZero do [
        if bSecBits < bW0 then [
          if bWidth < bTmp then [
            bWidth ← bWidth + bWidth; bSecBits ← bSecBits + bOne
          ] else [ bOk ← #1 ]
        ] else [ bOk ← #1 ]
      ]
    ])

/-- Exact execution of `clog2CapCode`, returning `M = min w₀ (Nat.clog 2 target)` in `bSecBits`
and `2 ^ M` in `bWidth` in `≤ 8 * M + 13` instructions. -/
theorem clog2CapCode_execWithin {w w₀ target : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (htarg : target = 0 ∨ Fits w (2 * target))
    {d : Data rBuild} (hw0 : d.regs bW0 = w₀) (ht : d.regs bTmp = target)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) :
    let M := min w₀ (Nat.clog 2 target)
    ∃ y, ExecWithin w clog2CapCode d y (8 * M + 13) ∧
      y.regs bSecBits = M ∧
      y.regs bWidth = 2 ^ M ∧
      y.mem = d.mem ∧
      (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bOk → y.regs r = d.regs r) := by
  intro M
  have hlt_iff : ∀ k, k < M ↔ k < w₀ ∧ 2 ^ k < target := fun k => by
    simp only [M, lt_min_iff, Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
  let I (u : Data rBuild) : Prop :=
    u.regs bSecBits ≤ M ∧ u.regs bWidth = 2 ^ u.regs bSecBits ∧
    (u.regs bOk = 0 ∨ (u.regs bOk = 1 ∧ u.regs bSecBits = M))
  obtain ⟨y, t, hy, ht_le, hM, hW⟩ : WP w clog2CapCode d fun y t =>
      t ≤ 8 * M + 13 ∧ y.regs bSecBits = M ∧ y.regs bWidth = 2 ^ M := by
    wram_exec [clog2CapCode]
    refine WP.loop_invariant (T := 6) I
      (fun u => (M - u.regs bSecBits) + if u.regs bOk = 0 then 1 else 0) ?_ ?_ ?_
    · refine ⟨?_, ?_, Or.inl (by wram_simp)⟩
      · wram_simp
        exact Nat.zero_le _
      · wram_simp
        rfl
    · intro v m ⟨hle, hpow, _⟩ hc
      wram_simp at hle hpow
      have hok0 : v bOk = 0 := by
        simp only [Cond.holds_eq] at hc
        wram_simp [h0] at hc
        exact hc
      have hfit_dbl : 2 ^ v bSecBits < target → Fits w (2 ^ v bSecBits + 2 ^ v bSecBits) :=
        fun hlt => htarg.elim (by omega) fun hf => by fits
      wram_exec [hw0, ht, h1, hpow]
      · have hltM : v bSecBits < M := (hlt_iff _).mpr ⟨‹_›, ‹_›⟩
        refine ⟨⟨?_, ?_, Or.inl (by wram_simp [hok0])⟩, ?_⟩
        · wram_simp
          omega
        · wram_simp [pow_succ]
          omega
        · wram_simp [hok0]
          omega
      · have heqM : v bSecBits = M :=
          le_antisymm hle (not_lt.mp fun h => absurd ((hlt_iff _).mp h).2 ‹_›)
        refine ⟨⟨?_, by wram_simp [hpow], Or.inr ⟨by wram_simp, by wram_simp [heqM]⟩⟩,
          by wram_simp [hok0, heqM]⟩
        wram_simp [heqM]
        exact le_rfl
      · have heqM : v bSecBits = M :=
          le_antisymm hle (not_lt.mp fun h => absurd ((hlt_iff _).mp h).1 ‹_›)
        refine ⟨⟨?_, by wram_simp [hpow], Or.inr ⟨by wram_simp, by wram_simp [heqM]⟩⟩,
          by wram_simp [hok0, heqM]⟩
        wram_simp [heqM]
        exact le_rfl
    · intro v m ⟨_, hpow, hok⟩ hnotc
      wram_simp at hpow hok
      have hok_ne : v bOk ≠ 0 := by
        simp only [Cond.holds_eq] at hnotc
        wram_simp [h0] at hnotc
        exact hnotc
      rcases hok with h | ⟨_, hMeq⟩
      · exact absurd h hok_ne
      · refine ⟨?_, by wram_simp [hMeq], by wram_simp [hMeq, hpow]⟩
        wram_simp
        omega
  exact ⟨y, hy.mono ht_le, hM, hW, hy.mem_eq (by decide), fun r h1' h2' h3' =>
    hy.regs_eq (by simp [clog2CapCode, Code.Preserves, Op.dest, Op.exactBin,
      h1'.symm, h2'.symm, h3'.symm])⟩

/-! ### Bucket counting and overflow-safe `∑ b_j² ≤ 4 n` check -/

/-- Zero `counts[0..m₀-1]` at `workBase` and tally bucket sizes of `keys[0..n-1]` under
`multiplyShift w₀ M₀ seed`. Runs in `≤ 5 * m₀ + 14 * n + 8` instructions. -/
private def countBucketsCode : Code .exact rBuild :=
  .seq (ram_exact[bKey ← bWork; bTmp ← bM0])
    (.seq zeroRangeCode
      (.seq (ram_exact[bI ← #0])
        (ram_exact[
          while bI < bN do [
            bAddr ← bIn + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
            bAddr ← bWork + bTmp; bTmp ← *bAddr; bTmp ← bTmp + bOne; *bAddr ← bTmp;
            bI ← bI + bOne
          ]
        ])))

/-- Exact execution of `countBucketsCode`: `y.mem (workBase + j)` equals the number of entries of
`keys` hashing to bucket `j`, leaving memory outside `[workBase, workBase + 2 ^ M₀)` unchanged. -/
private theorem countBucketsCode_execWithin {w w₀ M₀ inBase workBase : ℕ}
    (hw₀ : 0 < w₀) (hM₀ : M₀ ≤ w₀) (hw : 2 * w₀ ≤ w)
    (seed : Fin (2 ^ (w₀ - 1))) (keys : List (Fin (2 ^ w₀)))
    (hfit_in : Fits w (inBase + keys.length)) (hfit_work : Fits w (workBase + 2 ^ M₀))
    (hdisj : inBase + keys.length ≤ workBase ∨ workBase + 2 ^ M₀ ≤ inBase)
    {d : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), d.mem (inBase + i) = keys[i].val)
    (hin : d.regs bIn = inBase) (hn : d.regs bN = keys.length)
    (hwork : d.regs bWork = workBase) (hm0 : d.regs bM0 = 2 ^ M₀)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M₀)
    (hseed : d.regs bSeed = seed.val) :
    ∃ y, ExecWithin w countBucketsCode d y (5 * 2 ^ M₀ + 14 * keys.length + 8) ∧
      (∀ j < 2 ^ M₀, y.mem (workBase + j) =
        (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
      (∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → y.mem a = d.mem a) := by
  let I (k : ℕ) (u : Data rBuild) : Prop :=
    (∀ j < 2 ^ M₀, u.mem (workBase + j) =
      ((keys.take k).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
    (∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → u.mem a = d.mem a)
  refine WP.exists_execWithin ?_
  wram_exec [countBucketsCode, hwork, hm0]
  wram_call (zeroRangeCode_execWithin hfit_work ..) framed [h0, h1] with v₀ m₀ ⟨hzero, hfr0⟩
  wram_exec []
  refine WP.loop_count (N := keys.length) (T := 12) I (by decide) (by wram_simp [hn])
    (by wram_simp [Nat.zero_le])
    ⟨fun j hj => by wram_simp; exact hzero (workBase + j) (by omega) (by omega),
      fun a ha => by wram_simp [hfr0 a ha]⟩
    ?_ ?_
  · intro k hk v m hidx ⟨hcnt, hframe⟩
    wram_simp [I, Data.havoc_mem] at hidx hcnt hframe
    let x := keys[k]'hk
    have hmem_x : m (inBase + k) = x.val := (hframe _ (by omega)).trans (hkeys _ hk)
    have hhj : multiplyShift w₀ M₀ seed x < 2 ^ M₀ := multiplyShift_lt hM₀ seed x
    have hcnt_lt : m (workBase + multiplyShift w₀ M₀ seed x) < keys.length := by
      rw [hcnt _ hhj]
      have hfl := List.length_filter_le (fun y => decide (multiplyShift w₀ M₀ seed y =
        multiplyShift w₀ M₀ seed x)) (keys.take k)
      rw [List.length_take] at hfl
      omega
    have hfit_cnt1 : Fits w (m (workBase + multiplyShift w₀ M₀ seed x) + 1) := by fits
    wram_exec [hidx, hin, hmem_x]
    wram_call (mulShiftBuild_exec (M := M₀) hw₀ hw seed x) [h1, h2, hseed, hmask, hshift]
    wram_exec [hidx, hwork, h1]
    refine ⟨by wram_simp, fun j hj => ?_, fun a ha => ?_⟩
    · wram_simp
      rw [take_succ_filter_eq keys _ hk, List.length_append, ← hcnt j hj]
      by_cases hjeq : multiplyShift w₀ M₀ seed x = j
      · simp [x, hjeq]
      · have hne : workBase + j ≠ workBase + multiplyShift w₀ M₀ seed x := by omega
        simp [x, hjeq, Function.update_of_ne hne, Data.havoc_mem]
    · wram_simp [show a ≠ workBase + multiplyShift w₀ M₀ seed x by omega, hframe a ha]
  · intro v m _ hI
    wram_simp [I, Data.havoc_mem] at hI ⊢
    exact ⟨by omega, by simpa using hI.1, hI.2⟩

/-- Check whether `∑_{j < m₀} counts[j]^2 ≤ 4 * n` without overflowing `w` bits on large buckets
(guarding `b_j² ≤ rem` via exact division `b_j ≤ rem / b_j`), setting `bOk = 1` iff the bound
holds. Runs in `≤ 12 * m₀ + 6` instructions and preserves all memory. -/
private def checkSumSqCode : Code .exact rBuild :=
  .seq (ram_exact[bTarget ← bN + bN; bTarget ← bTarget + bTarget; bOk ← #1; bJ ← #0])
    (ram_exact[
      while bJ < bM0 do [
        if bOk = bOne then [
          bAddr ← bWork + bJ; bKey ← *bAddr;
          if bZero < bKey then [
            bTmp ← bTarget / bKey;
            if bTmp < bKey then [ bOk ← #0 ] else [ bTmp ← bKey * bKey; bTarget ← bTarget - bTmp ]
          ] else [ bTmp ← bZero ]
        ] else [ bTmp ← bZero ];
        bJ ← bJ + bOne
      ]
    ])

/-- Exact execution of `checkSumSqCode`: `y.regs bOk = 1 ↔ ∑ j < m₀, cnt j ^ 2 ≤ 4 * n`, running
in `≤ 12 * m₀ + 6` instructions without `w`-bit overflow. Memory and unwritten registers are
preserved via `ExecWithin.mem_eq` and `ExecWithin.regs_eq`. -/
private theorem checkSumSqCode_execWithin {w n m₀ workBase : ℕ} (hw : 2 ≤ w)
    (hfit_4n : Fits w (4 * n)) (hfit_work : Fits w (workBase + m₀))
    (cnt : ℕ → ℕ) {d : Data rBuild}
    (hcnt : ∀ j < m₀, d.mem (workBase + j) = cnt j)
    (hn : d.regs bN = n) (hwork : d.regs bWork = workBase) (hm0 : d.regs bM0 = m₀)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) :
    ∃ y, ExecWithin w checkSumSqCode d y (12 * m₀ + 6) ∧
      (y.regs bOk = 1 ↔ ∑ j ∈ Finset.range m₀, cnt j ^ 2 ≤ 4 * n) ∧
      (y.regs bOk = 0 ∨ y.regs bOk = 1) := by
  let I (k : ℕ) (u : Data rBuild) : Prop :=
    u.mem = d.mem ∧
    ((u.regs bOk = 1 ∧ (∑ j ∈ Finset.range k, cnt j ^ 2) ≤ 4 * n ∧
        u.regs bTarget = 4 * n - ∑ j ∈ Finset.range k, cnt j ^ 2) ∨
      (u.regs bOk = 0 ∧ 4 * n < ∑ j ∈ Finset.range k, cnt j ^ 2))
  refine WP.exists_execWithin ?_
  wram_exec [checkSumSqCode, hn]
  refine WP.loop_count (N := m₀) (T := 10) I (by decide) (by wram_simp [hm0])
    (by wram_simp [Nat.zero_le])
    ⟨rfl, Or.inl ⟨by wram_simp, by simp, by
      wram_simp [Finset.sum_range_zero]
      omega⟩⟩ ?_ ?_
  · intro k hk v m hidx ⟨hm, hst⟩
    wram_simp [I, Data.havoc_mem] at hidx hm hst
    subst hm
    have hmemj : d.mem (workBase + k) = cnt k := hcnt _ hk
    have hSsucc : ∑ j ∈ Finset.range (k + 1), cnt j ^ 2 =
        (∑ j ∈ Finset.range k, cnt j ^ 2) + cnt k * cnt k := by
      rw [Finset.sum_range_succ, sq]
    have hrem_le : v bOk = 1 → v bTarget ≤ 4 * n := fun h => by
      rcases hst with ⟨_, _, ht⟩ | ⟨h0', _⟩ <;> omega
    have hsq_le : v bOk = 1 → 0 < cnt k → ¬(v bTarget / cnt k < cnt k) →
        cnt k * cnt k ≤ v bTarget := fun _ hpos hge =>
      (Nat.le_div_iff_mul_le hpos).mp (not_lt.mp hge)
    wram_exec [hidx, hwork, h0, h1, hmemj]
    · rcases hst with ⟨_, hSle, ht⟩ | ⟨h0', _⟩
      · have hgt : v bTarget < cnt k * cnt k :=
          lt_of_not_ge fun h => not_le.mpr ‹_› ((Nat.le_div_iff_mul_le ‹_›).mpr h)
        exact ⟨by wram_simp, by wram_simp, Or.inr ⟨by wram_simp, by wram_simp [hSsucc]; omega⟩⟩
      · omega
    · rcases hst with ⟨_, hSle, ht⟩ | ⟨h0', _⟩
      · have hle_sq := hsq_le ‹_› ‹_› ‹_›
        exact ⟨by wram_simp, by wram_simp, Or.inl ⟨by wram_simp [‹v bOk = 1›],
          by wram_simp [hSsucc]; omega, by wram_simp [hSsucc]; omega⟩⟩
      · omega
    · have h0c : cnt k = 0 := by omega
      rcases hst with ⟨_, hSle, ht⟩ | ⟨h0', _⟩
      · exact ⟨by wram_simp, by wram_simp, Or.inl ⟨by wram_simp [‹v bOk = 1›],
          by wram_simp [hSsucc, h0c]; omega, by wram_simp [hSsucc, h0c]; omega⟩⟩
      · omega
    · rcases hst with ⟨h1', _, _⟩ | ⟨h0', hSgt⟩
      · exact absurd h1' ‹_›
      · exact ⟨by wram_simp, by wram_simp,
          Or.inr ⟨by wram_simp [h0'], by wram_simp [hSsucc]; omega⟩⟩
  · intro v m _ ⟨_, hyst⟩
    wram_simp [I, Data.havoc_mem] at hyst ⊢
    rcases hyst with ⟨h1', hle', _⟩ | ⟨h0', hgt'⟩
    · exact ⟨by omega, by simp [h1', hle'], Or.inr h1'⟩
    · exact ⟨by omega, by simp [h0', not_le.mpr hgt'], Or.inl h0'⟩

/-- Internal boundary witness for `checkSumSqCode`: at `w = 4` (`2 ^ 4 = 16`), `n = 3`
(`4 * n = 12 < 16`), a bucket of size `4` has `4 ^ 2 = 16` which overflows `4` bits, yet
`checkSumSqCode` guards via `rem / b < b` and returns `bOk = 0` without faulting. -/
private example :
    let d : Data rBuild :=
      { regs := fun r =>
          if r = bN then 3
          else if r = bWork then 0
          else if r = bM0 then 4
          else if r = bZero then 0
          else if r = bOne then 1
          else 0
        mem := fun a => if a = 0 then 4 else 0 }
    ∃ y, ExecWithin 4 checkSumSqCode d y 54 ∧ y.regs bOk = 0 ∧ y.mem = d.mem := by
  intro d
  let cnt (j : ℕ) : ℕ := if j = 0 then 4 else 0
  obtain ⟨y, hy, hok, hbit⟩ := checkSumSqCode_execWithin (w := 4) (n := 3) (m₀ := 4)
    (workBase := 0) (d := d) (by decide) (by decide) (by decide) cnt
    (fun j _ => by simp [d, cnt]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hgt : ¬(∑ j ∈ Finset.range 4, cnt j ^ 2 ≤ 4 * 3) := by decide
  have h0 : y.regs bOk = 0 := hbit.resolve_right fun h1 => hgt (hok.mp h1)
  exact ⟨y, hy, h0, hy.mem_eq (by decide)⟩

/-- Combined Phase-1 deterministic trial: counts top-level bucket sizes and checks `∑ b_j² ≤ 4 n`.
Runs in `≤ 17 * m₀ + 14 * n + 14` instructions. -/
def countAndCheckCode : Code .exact rBuild :=
  .seq countBucketsCode checkSumSqCode

/-- Exact execution of `countAndCheckCode` on a duplicate-free key list `keys`. -/
theorem countAndCheckCode_execWithin {w w₀ M₀ inBase workBase : ℕ}
    (hw₀ : 0 < w₀) (hM₀ : M₀ ≤ w₀) (hw : 2 * w₀ ≤ w)
    (seed : Fin (2 ^ (w₀ - 1))) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_work : Fits w (workBase + 2 ^ M₀))
    (hfit_4n : Fits w (4 * keys.length))
    (hdisj : inBase + keys.length ≤ workBase ∨ workBase + 2 ^ M₀ ≤ inBase)
    {d : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), d.mem (inBase + i) = keys[i].val)
    (hin : d.regs bIn = inBase) (hn : d.regs bN = keys.length)
    (hwork : d.regs bWork = workBase) (hm0 : d.regs bM0 = 2 ^ M₀)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M₀)
    (hseed : d.regs bSeed = seed.val) :
    ∃ y, ExecWithin w countAndCheckCode d y (17 * 2 ^ M₀ + 14 * keys.length + 14) ∧
      (∀ r, r ≠ bI → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bTarget → r ≠ bOk →
        y.regs r = d.regs r) ∧
      (∀ j < 2 ^ M₀,
        y.mem (workBase + j) =
          (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
      (∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → y.mem a = d.mem a) ∧
      (y.regs bOk = 1 ↔
        ∑ j ∈ Finset.range (2 ^ M₀),
          (keys.toFinset.filter fun x => multiplyShift w₀ M₀ seed x = j).card ^ 2 ≤
            4 * keys.length) ∧
      (y.regs bOk = 0 ∨ y.regs bOk = 1) := by
  obtain ⟨y, t, hy, ht, hcnt, hfr, hok, hbit⟩ : WP w countAndCheckCode d fun y t =>
      t ≤ 17 * 2 ^ M₀ + 14 * keys.length + 14 ∧
      (∀ j < 2 ^ M₀, y.mem (workBase + j) =
        (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
      (∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → y.mem a = d.mem a) ∧
      (y.regs bOk = 1 ↔
        ∑ j ∈ Finset.range (2 ^ M₀),
          (keys.toFinset.filter fun x => multiplyShift w₀ M₀ seed x = j).card ^ 2 ≤
            4 * keys.length) ∧
      (y.regs bOk = 0 ∨ y.regs bOk = 1) := by
    unfold countAndCheckCode
    wram_call (countBucketsCode_execWithin hw₀ hM₀ hw seed keys hfit_in hfit_work hdisj hkeys)
      with u ⟨hucnt, huframe⟩
    let cnt (j : ℕ) : ℕ :=
      (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length
    have hw2 : 2 ≤ w := by omega
    wram_call (checkSumSqCode_execWithin hw2 hfit_4n hfit_work cnt hucnt)
      with y ⟨hyok, hybit⟩
    have hymem : y.mem = u.mem := by mem_frame
    have hsum : ∑ j ∈ Finset.range (2 ^ M₀), cnt j ^ 2 =
        ∑ j ∈ Finset.range (2 ^ M₀),
          (keys.toFinset.filter fun x => multiplyShift w₀ M₀ seed x = j).card ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
      dsimp only [cnt]
      rw [nodup_length_filter_eq_card hnd]
      simp only [decide_eq_true_eq]
    exact ⟨by omega, fun j hj => hymem ▸ hucnt j hj, fun a ha => hymem ▸ huframe a ha,
      hsum ▸ hyok, hybit⟩
  exact ⟨y, hy.mono ht, fun r h1' h2' h3' h4' h5' h6' h7' =>
    hy.regs_eq (by simp [countAndCheckCode, countBucketsCode, checkSumSqCode, zeroRangeCode,
      mulShiftBuild_preserves h5', Code.Preserves, Op.dest, Op.exactBin,
      h1'.symm, h2'.symm, h3'.symm, h4'.symm, h5'.symm, h6'.symm, h7'.symm]),
    hcnt, hfr, hok, hbit⟩

/-! ### Prefix sums and key scattering (`prefixSumsCode`, `scatterKeysCode`) -/

/-- Compute prefix sums `starts[j] = ∑_{k < j} counts[k]` at `workBase + m₀ + j` and matching
cursors `cursor[j] = starts[j]` at `workBase + 2 * m₀ + j` for `j < m₀` in `≤ 11 * m₀ + 4`
instructions. -/
def prefixSumsCode : Code .exact rBuild :=
  .seq (ram_exact[bStart ← #0; bJ ← #0])
    (ram_exact[
      while bJ < bM0 do [
        bAddr ← bWork + bM0; bAddr ← bAddr + bJ; *bAddr ← bStart;
        bAddr ← bAddr + bM0; *bAddr ← bStart;
        bAddr ← bWork + bJ; bTmp ← *bAddr; bStart ← bStart + bTmp; bJ ← bJ + bOne
      ]
    ])

/-- Exact execution of `prefixSumsCode`: writes `starts[j]` and `cursor[j]` equal to
`∑_{k < j} cnt k` for all `j < m₀`, leaving memory outside `[workBase + m₀, workBase + 3 * m₀)`
unchanged. -/
theorem prefixSumsCode_execWithin {w m₀ workBase n : ℕ}
    (hfit_work : Fits w (workBase + 3 * m₀)) (hfit_n : Fits w n)
    (cnt : ℕ → ℕ) (hsum_le : ∑ j ∈ Finset.range m₀, cnt j ≤ n)
    {d : Data rBuild}
    (hcnt : ∀ j < m₀, d.mem (workBase + j) = cnt j)
    (hwork : d.regs bWork = workBase) (hm0 : d.regs bM0 = m₀) (h1 : d.regs bOne = 1) :
    ∃ y, ExecWithin w prefixSumsCode d y (11 * m₀ + 4) ∧
      (∀ r, r ≠ bStart → r ≠ bJ → r ≠ bAddr → r ≠ bTmp → y.regs r = d.regs r) ∧
      (∀ j < m₀, y.mem (workBase + m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
      (∀ j < m₀, y.mem (workBase + 2 * m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
      (∀ a, a < workBase + m₀ ∨ workBase + 3 * m₀ ≤ a → y.mem a = d.mem a) := by
  let I (k : ℕ) (u : Data rBuild) : Prop :=
    u.regs bStart = ∑ t ∈ Finset.range k, cnt t ∧
    (∀ j < k, u.mem (workBase + m₀ + j) = ∑ t ∈ Finset.range j, cnt t) ∧
    (∀ j < k, u.mem (workBase + 2 * m₀ + j) = ∑ t ∈ Finset.range j, cnt t) ∧
    (∀ a, a < workBase + m₀ ∨ workBase + 3 * m₀ ≤ a → u.mem a = d.mem a)
  obtain ⟨y, t, hy, ht, hst, hcu, hfr⟩ : WP w prefixSumsCode d fun y t =>
      t ≤ 11 * m₀ + 4 ∧
      (∀ j < m₀, y.mem (workBase + m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
      (∀ j < m₀, y.mem (workBase + 2 * m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
      (∀ a, a < workBase + m₀ ∨ workBase + 3 * m₀ ≤ a → y.mem a = d.mem a) := by
    wram_exec [prefixSumsCode]
    refine WP.loop_count (N := m₀) (T := 9) I (by decide) (by wram_simp [hm0])
      (by wram_simp [Nat.zero_le])
      ⟨by wram_simp [Finset.sum_range_zero], fun _ h => by wram_simp at h,
        fun _ h => by wram_simp at h, fun _ _ => rfl⟩ ?_ ?_
    · intro k hk v m hidx ⟨hst, hstarts, hcurs, hframe⟩
      wram_simp [I, Data.havoc_mem] at hidx hst hstarts hcurs hframe
      have hmemj : m (workBase + k) = cnt k := (hframe _ (by omega)).trans (hcnt _ hk)
      have hsum_succ : ∑ t ∈ Finset.range (k + 1), cnt t ≤ n :=
        (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans hsum_le
      have hfit_s : Fits w (∑ t ∈ Finset.range k, cnt t + cnt k) :=
        hfit_n.of_le (by rw [← Finset.sum_range_succ]; exact hsum_succ)
      wram_exec [hidx, hwork, hm0, h1, hst,
        show workBase + m₀ + k + m₀ = workBase + 2 * m₀ + k by omega]
      refine ⟨by wram_simp,
        by wram_simp [Finset.sum_range_succ,
          show workBase + k ≠ workBase + 2 * m₀ + k by omega,
          show workBase + k ≠ workBase + m₀ + k by omega, hmemj],
        fun j hj => ?_, fun j hj => ?_, fun a ha => ?_⟩
      · have hne2 : workBase + m₀ + j ≠ workBase + 2 * m₀ + k := by omega
        by_cases hjeq : j = k
        · subst hjeq
          wram_simp [hne2]
        · wram_simp [show workBase + m₀ + j ≠ workBase + m₀ + k by omega, hne2,
            hstarts j (by omega)]
      · by_cases hjeq : j = k
        · subst hjeq
          wram_simp
        · wram_simp [show workBase + 2 * m₀ + j ≠ workBase + 2 * m₀ + k by omega,
            show workBase + 2 * m₀ + j ≠ workBase + m₀ + k by omega, hcurs j (by omega)]
      · wram_simp [show a ≠ workBase + m₀ + k by omega,
          show a ≠ workBase + 2 * m₀ + k by omega, hframe a ha]
    · intro v m _ ⟨_, hstarts, hcurs, hframe⟩
      wram_simp [I, Data.havoc_mem] at hstarts hcurs hframe ⊢
      exact ⟨by omega, hstarts, hcurs, hframe⟩
  exact ⟨y, hy.mono ht, fun r h1' h2' h3' h4' =>
    hy.regs_eq (by simp [prefixSumsCode, Code.Preserves, Op.dest, Op.exactBin,
      h1'.symm, h2'.symm, h3'.symm, h4'.symm]),
    hst, hcu, hfr⟩

/-- Scatter `keys[0..n-1]` into contiguous bucket slices at `workBase + 3 * m₀` using the running
cursors at `workBase + 2 * m₀` in `≤ 16 * n + 6` instructions. -/
def scatterKeysCode : Code .exact rBuild :=
  .seq (ram_exact[
    bSecBits ← bWork + bM0; bSecBits ← bSecBits + bM0; bWidth ← bSecBits + bM0; bI ← #0])
    (ram_exact[
      while bI < bN do [
        bAddr ← bIn + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
        bAddr ← bSecBits + bTmp; bStart ← *bAddr; bTmp ← bStart + bOne; *bAddr ← bTmp;
        bAddr ← bWidth + bStart; *bAddr ← bKey; bI ← bI + bOne
      ]
    ])

private theorem scatterKeys_update_slots {w₀ M₀ workBase i : ℕ}
    (hM₀ : M₀ ≤ w₀) (seed : Fin (2 ^ (w₀ - 1))) (keys : List (Fin (2 ^ w₀)))
    (hlt : i < keys.length) {mem : ℕ → ℕ}
    (hscat : ∀ j < 2 ^ M₀, ∀ k (hk : k <
        ((keys.take i).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length),
      mem (workBase + 3 * 2 ^ M₀ +
        (∑ t ∈ Finset.range j,
          (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = t))).length) + k) =
        (((keys.take i).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j)))[k]'hk).val) :
    let x := keys[i]'hlt
    let starts (j : ℕ) := ∑ t ∈ Finset.range j,
      (keys.filter (fun y => decide (multiplyShift w₀ M₀ seed y = t))).length
    let pref (n j : ℕ) :=
      ((keys.take n).filter (fun y => decide (multiplyShift w₀ M₀ seed y = j))).length
    let jx := multiplyShift w₀ M₀ seed x
    let mem' := Function.update
      (Function.update mem (workBase + 2 * 2 ^ M₀ + jx) (starts jx + pref i jx + 1))
      (workBase + 3 * 2 ^ M₀ + (starts jx + pref i jx)) x.val
    ∀ j < 2 ^ M₀, ∀ k (hk : k < pref (i + 1) j),
      mem' (workBase + 3 * 2 ^ M₀ + starts j + k) =
        (((keys.take (i + 1)).filter
          (fun y => decide (multiplyShift w₀ M₀ seed y = j)))[k]'hk).val := by
  intro x starts pref jx mem' j hj k hk
  let cnt (t : ℕ) := (keys.filter (fun y => decide (multiplyShift w₀ M₀ seed y = t))).length
  have hjx : jx < 2 ^ M₀ := multiplyShift_lt hM₀ seed x
  have hdisj_b : ∀ j₁ < 2 ^ M₀, ∀ j₂ < 2 ^ M₀, j₁ < j₂ → starts j₁ + cnt j₁ ≤ starts j₂ :=
    fun j₁ _ j₂ _ h =>
      (Finset.sum_range_succ cnt j₁).symm ▸ Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hpref_le : ∀ n t, pref n t ≤ cnt t := fun n t =>
    (List.Sublist.filter _ (List.take_sublist n keys)).length_le
  have hstep := take_succ_filter_eq keys (fun y => decide (multiplyShift w₀ M₀ seed y = j)) hlt
  have hne_c : workBase + 3 * 2 ^ M₀ + starts j + k ≠ workBase + 2 * 2 ^ M₀ + jx := by omega
  by_cases hjeq : jx = j
  · by_cases hkeq : k = pref i j
    · subst hkeq
      have ha : workBase + 3 * 2 ^ M₀ + starts j + pref i j =
          workBase + 3 * 2 ^ M₀ + (starts jx + pref i jx) := by rw [hjeq]; omega
      dsimp only [mem']; rw [ha, Function.update_self]; simp [hstep, x, jx, hjeq, pref]
    · have hklt : k < pref i j := by
        have : pref (i + 1) j = pref i j + 1 := by dsimp only [pref]; rw [hstep]; simp [x, jx, hjeq]
        omega
      have hne_sc : workBase + 3 * 2 ^ M₀ + starts j + k ≠
          workBase + 3 * 2 ^ M₀ + (starts jx + pref i jx) := by rw [hjeq]; omega
      dsimp only [mem']; rw [Function.update_of_ne hne_sc, Function.update_of_ne hne_c]
      simp only [hstep, List.getElem_append_left hklt]; exact hscat j hj k hklt
  · have hklt : k < pref i j := by
      have : pref (i + 1) j = pref i j := by dsimp only [pref]; rw [hstep]; simp [x, jx, hjeq]
      omega
    have hne_sc : workBase + 3 * 2 ^ M₀ + starts j + k ≠
        workBase + 3 * 2 ^ M₀ + (starts jx + pref i jx) := by
      rcases lt_or_gt_of_ne (Ne.symm hjeq) with h1' | h2'
      · have := hdisj_b j hj jx hjx h1'; have := hpref_le i j; omega
      · have hsucc_jx : pref (i + 1) jx = pref i jx + 1 := by
          dsimp only [pref]; rw [take_succ_filter_eq keys _ hlt]; simp [x, jx]
        have := hpref_le (i + 1) jx; have := hdisj_b jx hjx j hj h2'; omega
    dsimp only [mem']; rw [Function.update_of_ne hne_sc, Function.update_of_ne hne_c]
    simp only [hstep, List.getElem_append_left hklt]; exact hscat j hj k hklt

/-- Exact execution of `scatterKeysCode`: for every bucket `j < 2 ^ M₀` and `k < counts[j]`,
`y.mem (workBase + 3 * 2 ^ M₀ + starts[j] + k)` equals `(keys.filter (· ∈ bucket j))[k].val`. -/
theorem scatterKeysCode_execWithin {w w₀ M₀ inBase workBase : ℕ}
    (hw₀ : 0 < w₀) (hM₀ : M₀ ≤ w₀) (hw : 2 * w₀ ≤ w)
    (seed : Fin (2 ^ (w₀ - 1))) (keys : List (Fin (2 ^ w₀)))
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_work : Fits w (workBase + 3 * 2 ^ M₀ + keys.length))
    (hdisj : inBase + keys.length ≤ workBase + 2 * 2 ^ M₀ ∨
      workBase + 3 * 2 ^ M₀ + keys.length ≤ inBase)
    {d : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), d.mem (inBase + i) = keys[i].val)
    (hcurs0 : ∀ j < 2 ^ M₀, d.mem (workBase + 2 * 2 ^ M₀ + j) =
      ∑ t ∈ Finset.range j,
        (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = t))).length)
    (hin : d.regs bIn = inBase) (hn : d.regs bN = keys.length)
    (hwork : d.regs bWork = workBase) (hm0 : d.regs bM0 = 2 ^ M₀)
    (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M₀)
    (hseed : d.regs bSeed = seed.val) :
    let starts (j : ℕ) := ∑ t ∈ Finset.range j,
      (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = t))).length
    ∃ y, ExecWithin w scatterKeysCode d y (16 * keys.length + 6) ∧
      (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bStart →
        y.regs r = d.regs r) ∧
      (∀ j < 2 ^ M₀, ∀ k
          (hk : k < (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length),
        y.mem (workBase + 3 * 2 ^ M₀ + starts j + k) =
          ((keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j)))[k]'hk).val) ∧
      (∀ a, a < workBase + 2 * 2 ^ M₀ ∨ workBase + 3 * 2 ^ M₀ + keys.length ≤ a →
        y.mem a = d.mem a) := by
  intro starts
  let cnt (j : ℕ) := (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length
  let pref (i j : ℕ) :=
    ((keys.take i).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length
  have hsum : ∑ j ∈ Finset.range (2 ^ M₀), cnt j = keys.length := by
    have hlen := (List.flatMap_filter_key_perm (keys := List.range (2 ^ M₀)) (xs := keys)
      (multiplyShift w₀ M₀ seed) List.nodup_range fun y _ =>
      List.mem_range.mpr (multiplyShift_lt hM₀ seed y)).length_eq
    rwa [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hlen
  let I (i : ℕ) (u : Data rBuild) : Prop :=
    (∀ j < 2 ^ M₀, u.mem (workBase + 2 * 2 ^ M₀ + j) = starts j + pref i j) ∧
    (∀ j < 2 ^ M₀, ∀ k (hk : k < pref i j), u.mem (workBase + 3 * 2 ^ M₀ + starts j + k) =
      (((keys.take i).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j)))[k]'hk).val) ∧
    (∀ a, a < workBase + 2 * 2 ^ M₀ ∨ workBase + 3 * 2 ^ M₀ + keys.length ≤ a → u.mem a = d.mem a)
  obtain ⟨y, t, hy, ht, _, hsc, hfr⟩ : WP w scatterKeysCode d fun y t =>
      t ≤ 16 * keys.length + 6 ∧ I keys.length y := by
    wram_exec [scatterKeysCode, hwork, hm0,
      show workBase + 2 ^ M₀ + 2 ^ M₀ = workBase + 2 * 2 ^ M₀ by omega,
      show workBase + 2 * 2 ^ M₀ + 2 ^ M₀ = workBase + 3 * 2 ^ M₀ by omega]
    refine WP.loop_count (N := keys.length) (T := 14) I (by decide) (by wram_simp [hn])
      (by wram_simp [Nat.zero_le])
      ⟨fun j hj => by simpa [pref] using hcurs0 j hj,
        fun _ _ _ hk => by simp [pref] at hk, fun _ _ => rfl⟩ ?_
      (fun _ _ _ hI => ⟨by wram_simp; omega, hI⟩)
    intro i hi v m hidx ⟨hcurs, hscat, hframe⟩
    wram_simp [I, Data.havoc_mem] at hidx hcurs hscat hframe
    let x := keys[i]'hi
    let jx := multiplyShift w₀ M₀ seed x
    have hjx : jx < 2 ^ M₀ := multiplyShift_lt hM₀ seed x
    have hmem_x : m (inBase + i) = x.val := (hframe _ (by omega)).trans (hkeys _ hi)
    have hbound : starts jx + cnt jx ≤ keys.length := hsum ▸ (Finset.sum_range_succ cnt _).symm ▸
      Finset.sum_le_sum_of_subset (Finset.range_mono hjx)
    have hle : pref i jx + 1 ≤ cnt jx := by
      have h := (List.Sublist.filter (fun y => decide (multiplyShift w₀ M₀ seed y = jx))
        (List.take_sublist (i + 1) keys)).length_le
      rw [take_succ_filter_eq keys _ hi, List.length_append] at h
      simpa [x, jx, pref, cnt] using h
    wram_exec [hidx, hin, hmem_x]
    wram_call (mulShiftBuild_exec (M := M₀) hw₀ hw seed x) [h1, h2, hseed, hmask, hshift]
    wram_exec [hidx, hcurs _ hjx, h1, show multiplyShift w₀ M₀ seed x = jx from rfl]
    refine ⟨by wram_simp, fun j hj => ?_, fun j hj k hk => ?_, fun a ha => ?_⟩
    · wram_simp [show workBase + 2 * 2 ^ M₀ + j ≠
        workBase + 3 * 2 ^ M₀ + (starts jx + pref i jx) by omega]
      dsimp only [pref]
      rw [take_succ_filter_eq keys _ hi, List.length_append]
      by_cases hjeq : jx = j
      · wram_simp [hjeq]
        simp [x, jx, hjeq, Nat.add_assoc, starts]
      · wram_simp [show workBase + 2 * 2 ^ M₀ + j ≠ workBase + 2 * 2 ^ M₀ + jx by omega,
          hcurs j hj]
        simp [x, jx, hjeq, starts, pref]
    · wram_simp [Data.write_mem, Data.set_mem]
      exact scatterKeys_update_slots hM₀ seed keys hi hscat j hj k hk
    · wram_simp [show a ≠ workBase + 3 * 2 ^ M₀ + (starts jx + pref i jx) by omega,
        show a ≠ workBase + 2 * 2 ^ M₀ + jx by omega, hframe a ha]
  exact ⟨y, hy.mono ht, fun r h1' h2' h3' h4' h5' h6' h7' =>
    hy.regs_eq (by simp [scatterKeysCode, mulShiftBuild_preserves h6', Code.Preserves, Op.dest,
      Op.exactBin, h1'.symm, h2'.symm, h3'.symm, h4'.symm, h5'.symm, h6'.symm, h7'.symm]),
    fun j hj k hk => by simpa [pref] using hsc j hj k (by simpa [pref] using hk), hfr⟩

/-! ### Secondary block trial insertion (`secTryInsertCode`) -/

/-- Zero secondary block `[outBase + relOff, outBase + relOff + width)` and attempt to insert the
`bTarget` scattered keys at `[bStart, bStart + bTarget)` using `multiplyShift w₀ M seed` into slots
`x + 1`. Sets `bOk = 1` iff no collision occurs (equivalently, the hash is injective on the bucket).
Runs in `≤ 5 * width + 16 * b_j + 9` instructions. -/
def secTryInsertCode : Code .exact rBuild :=
  .seq (ram_exact[bKey ← bBase + bRelOff; bTmp ← bWidth])
    (.seq zeroRangeCode
      (.seq (ram_exact[bOk ← #1; bI ← #0])
        (ram_exact[
          while bI < bTarget do [
            bAddr ← bStart + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
            bAddr ← bBase + bRelOff; bAddr ← bAddr + bTmp; bTmp ← *bAddr;
            if bTmp = bZero then [ bTmp ← bKey + bOne; *bAddr ← bTmp ] else [ bOk ← #0 ];
            bI ← bI + bOne
          ]
        ])))

private theorem injOn_take_succ_iff {α β : Type*} [DecidableEq α] {f : α → β} {L : List α}
    (hnd : L.Nodup) {i : ℕ} (hi : i < L.length) :
    Set.InjOn f ((L.take (i + 1)).toFinset : Set α) ↔
      Set.InjOn f ((L.take i).toFinset : Set α) ∧ ∀ z ∈ L.take i, f z ≠ f (L[i]'hi) := by
  have htake : ∀ z, z ∈ L.take (i + 1) ↔ z ∈ L.take i ∨ z = L[i]'hi := fun z => by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append,
      List.mem_singleton]
  have hx_not : L[i]'hi ∉ L.take i := fun hmem => by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    have hltj : j < i := by rw [List.length_take] at hj; omega
    have h := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩)
      (by simpa [List.getElem_take] using hjeq)
    simp only [Fin.mk.injEq] at h; omega
  refine ⟨fun hinj => ⟨hinj.mono fun z hz => by
        simp only [Finset.mem_coe, List.mem_toFinset, htake] at hz ⊢; exact Or.inl hz,
      fun z hz hfz => hx_not (hinj (by simp [htake, hz]) (by simp [htake]) hfz ▸ hz)⟩,
    fun ⟨hinj, hno⟩ a ha b hb hab => ?_⟩
  simp only [Finset.mem_coe, List.mem_toFinset, htake] at ha hb
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact hinj (by simpa using ha) (by simpa using hb) hab
  · exact absurd hab (hno a ha)
  · exact absurd hab.symm (hno b hb)
  · rfl

private theorem secTryInsert_update_slots {w₀ M outBase relOff i : ℕ}
    (seed : Fin (2 ^ (w₀ - 1))) {L : List (Fin (2 ^ w₀))} (hlt : i < L.length)
    {mem : ℕ → ℕ} (hs_lt : multiplyShift w₀ M seed (L[i]'hlt) < 2 ^ M)
    (hempty : mem (outBase + relOff + multiplyShift w₀ M seed (L[i]'hlt)) = 0)
    (hslots : ∀ s < 2 ^ M,
      (mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L.take i, multiplyShift w₀ M seed x ≠ s) ∧
      (∀ x ∈ L.take i, multiplyShift w₀ M seed x = s → mem (outBase + relOff + s) = x.val + 1)) :
    let x := L[i]'hlt
    let mem' := Function.update mem (outBase + relOff + multiplyShift w₀ M seed x) (x.val + 1)
    ∀ s < 2 ^ M,
      (mem' (outBase + relOff + s) = 0 ↔ ∀ z ∈ L.take (i + 1), multiplyShift w₀ M seed z ≠ s) ∧
      (∀ z ∈ L.take (i + 1), multiplyShift w₀ M seed z = s →
        mem' (outBase + relOff + s) = z.val + 1) := by
  intro x mem' s hs
  have htake : ∀ z, z ∈ L.take (i + 1) ↔ z ∈ L.take i ∨ z = x := fun z => by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.mem_append,
      List.mem_singleton]
  have hno := (hslots (multiplyShift w₀ M seed x) hs_lt).1.mp hempty
  by_cases hseq : s = multiplyShift w₀ M seed x
  · subst hseq
    refine ⟨by simp [mem', htake], fun z hz hzx => ?_⟩
    rcases (htake z).mp hz with hz' | rfl
    · exact absurd hzx (hno z hz')
    · simp [mem']
  · have hne : outBase + relOff + s ≠ outBase + relOff + multiplyShift w₀ M seed x := by omega
    dsimp only [mem']; rw [Function.update_of_ne hne]
    refine ⟨⟨fun h0' z hz => ?_, fun hall => (hslots s hs).1.mpr fun z hz =>
      hall z ((htake z).mpr (Or.inl hz))⟩, fun z hz hzs => ?_⟩
    · rcases (htake z).mp hz with hz' | rfl
      · exact (hslots s hs).1.mp h0' z hz'
      · exact Ne.symm hseq
    · rcases (htake z).mp hz with hz' | rfl
      · exact (hslots s hs).2 z hz' hzs
      · exact absurd hzs.symm hseq

/-- Exact execution of `secTryInsertCode` on a duplicate-free bucket slice
`L : List (Fin (2 ^ w₀))`: `y.regs bOk = 1 ↔ Set.InjOn (multiplyShift w₀ M seed) (L.toFinset)`,
and when `bOk = 1` every slot `s < 2 ^ M` holds `x.val + 1` for the unique `x ∈ L` hashing to `s`
or `0` if empty. -/
theorem secTryInsertCode_execWithin {w w₀ M outBase relOff sliceBase : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w)
    (seed : Fin (2 ^ (w₀ - 1))) {L : List (Fin (2 ^ w₀))} (hnd : L.Nodup)
    (hfit_blk : Fits w (outBase + relOff + 2 ^ M))
    (hfit_slice : Fits w (sliceBase + L.length))
    (hdisj : sliceBase + L.length ≤ outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ sliceBase)
    {d : Data rBuild}
    (hslice : ∀ k (hk : k < L.length), d.mem (sliceBase + k) = L[k].val)
    (hbase : d.regs bBase = outBase) (hrel : d.regs bRelOff = relOff)
    (hstart : d.regs bStart = sliceBase) (htarg : d.regs bTarget = L.length)
    (hwidth : d.regs bWidth = 2 ^ M)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M)
    (hseed : d.regs bSeed = seed.val) :
    ∃ y, ExecWithin w secTryInsertCode d y (5 * 2 ^ M + 16 * L.length + 9) ∧
      (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → y.regs r = d.regs r) ∧
      (y.regs bOk = 1 ↔ Set.InjOn (multiplyShift w₀ M seed) (L.toFinset : Set (Fin (2 ^ w₀)))) ∧
      (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧
      (y.regs bOk = 1 → ∀ s < 2 ^ M,
        (y.mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L, multiplyShift w₀ M seed x ≠ s) ∧
        (∀ x ∈ L, multiplyShift w₀ M seed x = s → y.mem (outBase + relOff + s) = x.val + 1)) ∧
      (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → y.mem a = d.mem a) := by
  let I (i : ℕ) (u : Data rBuild) : Prop :=
    (u.regs bOk = 0 ∨ u.regs bOk = 1) ∧
    (u.regs bOk = 1 ↔
      Set.InjOn (multiplyShift w₀ M seed) ((L.take i).toFinset : Set (Fin (2 ^ w₀)))) ∧
    (u.regs bOk = 1 → ∀ s < 2 ^ M,
      (u.mem (outBase + relOff + s) = 0 ↔
        ∀ x ∈ L.take i, multiplyShift w₀ M seed x ≠ s) ∧
      (∀ x ∈ L.take i, multiplyShift w₀ M seed x = s →
        u.mem (outBase + relOff + s) = x.val + 1)) ∧
    (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → u.mem a = d.mem a)
  obtain ⟨y, t, hy, ht, hbit, hok, hsl, hfr⟩ : WP w secTryInsertCode d fun y t =>
      t ≤ 5 * 2 ^ M + 16 * L.length + 9 ∧ I L.length y := by
    wram_exec [secTryInsertCode, hbase, hrel, hwidth]
    wram_call (zeroRangeCode_execWithin hfit_blk ..) framed [h0, h1] with v₀ m₀ ⟨hzero, hfr0⟩
    wram_exec []
    refine WP.loop_count (N := L.length) (T := 14) I (by decide) (by wram_simp [htarg])
      (by wram_simp [Nat.zero_le])
      ⟨Or.inr (by wram_simp),
        by
          wram_simp
          simp,
        fun _ s hs => by
          wram_simp
          simp [hzero (outBase + relOff + s) (by omega) (by omega)],
        fun a ha => by wram_simp [hfr0 a ha]⟩ ?_ (fun _ _ _ hI => ⟨by
          wram_simp
          omega, hI⟩)
    intro i hi v m hidx ⟨hbit, hok_iff, hslots, hframe⟩
    wram_simp [I, Data.havoc_mem] at hidx hbit hok_iff hslots hframe
    let x := L[i]'hi
    have hmem_x : m (sliceBase + i) = x.val := (hframe _ (by omega)).trans (hslice _ hi)
    have hs_lt : multiplyShift w₀ M seed x < 2 ^ M := multiplyShift_lt hM seed x
    have hx_lt : x.val < 2 ^ w₀ := x.isLt
    have hinj_succ := injOn_take_succ_iff (f := multiplyShift w₀ M seed) hnd hi
    wram_exec [hidx, hstart, hmem_x]
    wram_call (mulShiftBuild_exec (M := M) hw₀ hw seed x) [h1, h2, hseed, hmask, hshift]
    wram_exec [hidx, hbase, hrel, h0, h1]
    · refine ⟨by wram_simp, by wram_simp; exact hbit,
        by wram_simp [hinj_succ, ← hok_iff]
           exact ⟨fun hok1 => ⟨hok1, (hslots hok1 (multiplyShift w₀ M seed x) hs_lt).1.mp ‹_›⟩,
             fun h => h.1⟩,
        fun hok1 s hs => by
          wram_simp at hok1
          wram_simp [Data.write_mem, Data.set_mem]
          exact secTryInsert_update_slots seed hi hs_lt ‹_› (hslots hok1) s hs,
        fun a ha => by
          wram_simp [show a ≠ outBase + relOff + multiplyShift w₀ M seed x by omega, hframe a ha]⟩
    · have hne0 : m (outBase + relOff + multiplyShift w₀ M seed x) ≠ 0 := ‹_›
      refine ⟨by wram_simp, Or.inl (by wram_simp),
        by wram_simp [hinj_succ, ← hok_iff]
           exact ⟨False.elim, fun ⟨hok1, hno⟩ =>
             hne0 ((hslots hok1 (multiplyShift w₀ M seed x) hs_lt).1.mpr hno)⟩,
        fun h => by wram_simp at h, fun a ha => by wram_simp [hframe a ha]⟩
  exact ⟨y, hy.mono ht, fun r h1' h2' h3' h4' h5' =>
    hy.regs_eq (by simp [secTryInsertCode, zeroRangeCode, mulShiftBuild_preserves h2',
      Code.Preserves, Op.dest, Op.exactBin, h1'.symm, h2'.symm, h3'.symm, h4'.symm, h5'.symm]),
    by simpa using hok, hbit, fun h1' s hs => by simpa using hsl h1' s hs, hfr⟩

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
