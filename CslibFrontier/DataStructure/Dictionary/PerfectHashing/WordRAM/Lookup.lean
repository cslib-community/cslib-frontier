/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Layout
public import CslibFrontier.DataStructure.WordRAM.StateTransition
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits

/-!
# Fixed `O(1)` Word-RAM lookup program for FKS perfect hashing

This file implements a **single fixed** structured Word-RAM program `lookupCode : Code .exact 15`
(lifted to `Basis.standard` via `SubroutineCode.toStandard` / `StateTransitionImpl.toStandard`)
that answers static membership queries against any concrete Word-RAM FKS table
(`Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Table`) stored at runtime address `base`.

No code is specialized on the key count `n`, universe bit-width `w₀`, top-level shift `M₀`, base
address `base`, or machine word width `w`: the program reads `w₀`, `M₀`, and `topSeed` from the
3-word global header at `base`, guards `key < 2 ^ w₀` (rejecting out-of-universe `w`-bit keys
without arithmetic overflow), evaluates both multiply-shift hashes via the 5-instruction subroutine
`mulShiftInline`, rejects empty buckets in `O(1)` on `relOffset = 0`, and compares the secondary
slot word against `key + 1`.

Every path terminates in at most `lookupTime = 41` `Basis.exact` instructions (`0` memory writes,
`0` loops, `¬ lookupCode.ReadsWidth`) and uses `0` persistent registers (`input := fun _ => true`).

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.keySet`: the `Finset ℕ` of natural-number
  key values stored in `keys : List (Fin (2 ^ w₀))`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Query`, `staticMemberSpec`: static
  membership `StateTransitionSpec` over `Finset ℕ` for all `w`-bit query words.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.rLookup`, `lookupTime`: register count
  (`15`) and worst-case instruction bound (`41`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.mulShiftInline`, `lookupNonemptyCode`,
  `lookupCode`, `subroutineCode`: fixed exact-basis multiply-shift helper, nonempty-bucket probe,
  lookup code, and `SubroutineCode`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Rep`, `impl`, `implStandard`,
  `recoding`, `certificate`: `WordRAM.StateTransitionImpl` (exact and standard basis) and
  standalone `DynamicCertificate`.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.mulShiftInline_exec`: exact 5-instruction
  execution of runtime-parameterized multiply-shift hashing.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.lookupCode_execWithin`,
  `lookupCode_toStandard_execWithin`: exact membership correctness and worst-case `41`-instruction
  bound with unchanged memory (`y.mem = d.mem`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.lookupCode_not_readsWidth`: `lookupCode`
  does not read the machine word width.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.instruction_bound`, `client_spec`:
  worst-case `43`-instruction `DynamicCertificate` bound (including 1-instruction canonical
  recoding and terminal `halt`) and adaptive-client soundness from any represented static key set.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  Section 11.5][CLRS2009]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen and M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
-/

@[expose] public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Cslib.WordRAM Cslib.Probability
open scoped Cslib.WordRAM

/-! ### Static membership specification and key-set view -/

/-- Natural-number key set represented by `keys : List (Fin (2 ^ w₀))`. -/
def keySet {w₀ : ℕ} (keys : List (Fin (2 ^ w₀))) : Finset ℕ :=
  (keys.map Fin.val).toFinset

theorem mem_keySet_iff {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} {k : ℕ} :
    k ∈ keySet keys ↔ ∃ x ∈ keys, x.val = k := by
  simp [keySet]

theorem mem_keySet_val_iff {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} {x : Fin (2 ^ w₀)} :
    x.val ∈ keySet keys ↔ x ∈ keys := by
  simp only [mem_keySet_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ => by simpa [Fin.ext hxy] using hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem keySet_nil (w₀ : ℕ) : keySet ([] : List (Fin (2 ^ w₀))) = ∅ := rfl

/-- Static membership query operation on natural-number keys. -/
inductive Query where
  /-- Test whether key `x` belongs to the stored static set. -/
  | member (x : ℕ)
  deriving DecidableEq, Repr

/-- Static dictionary membership `StateTransitionSpec` at word width `w`: every `w`-bit query
`Query.member x` leaves the stored set `s : Finset ℕ` unchanged and returns `decide (x ∈ s)`. -/
abbrev staticMemberSpec (w : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := Finset ℕ)
    (Op := Query)
    (Result := fun _ => Bool)
    (fun s q => match q with | .member x => (s, decide (x ∈ s)))
    (fun _ q => match q with | .member x => Fits w x)

/-! ### Fixed `Fin 15` register layout and Word-RAM programs (`Basis.exact`) -/

/-- Number of registers used by the fixed FKS lookup subroutine. -/
abbrev rLookup : ℕ := 15

/-- Worst-case instruction bound for `lookupCode` across all execution paths. -/
abbrev lookupTime : ℕ := 41

namespace Reg

/-- Base address of the table (`0`, also `SubroutineCode.baseReg`). -/
abbrev regBase : Fin rLookup := 0
/-- Query key `x` (`1`). -/
abbrev regKey : Fin rLookup := 1
/-- Output Boolean word: `1` for member, `0` for absent (`2`, also `SubroutineCode.output`). -/
abbrev regOut : Fin rLookup := 2
/-- Allocation frontier register (`3`, `SubroutineCode.frontierReg`). -/
abbrev regFrontier : Fin rLookup := 3
/-- Constant `0` register (`4`, also `SubroutineCode.zeroReg`). -/
abbrev regZero : Fin rLookup := 4
/-- Constant `1` register (`5`, also `SubroutineCode.oneReg`). -/
abbrev regOne : Fin rLookup := 5
/-- Constant `2` register (`6`, also `SubroutineCode.curReg` during `zeroFillCode`). -/
abbrev regTwo : Fin rLookup := 6
/-- Constant `3` register (`7`, also `initParams 0 = w₀`). -/
abbrev regThree : Fin rLookup := 7
/-- Loaded universe bit-width `w₀` (`8`, also `initParams 1 = space`). -/
abbrev regW0 : Fin rLookup := 8
/-- Universe bitmask `2 ^ w₀ - 1` (`9`). -/
abbrev regMask : Fin rLookup := 9
/-- Memory address scratch register (`10`). -/
abbrev regAddr : Fin rLookup := 10
/-- Right-shift amount `w₀ - M` (`11`). -/
abbrev regShift : Fin rLookup := 11
/-- Loaded multiply-shift seed `b` (`12`). -/
abbrev regSeed : Fin rLookup := 12
/-- Loaded bucket relative block offset (`13`). -/
abbrev regRelOff : Fin rLookup := 13
/-- General arithmetic/load scratch register (`14`). -/
abbrev regTmp : Fin rLookup := 14

end Reg

open Reg

/-- 5-instruction runtime-parameterized multiply-shift evaluation over `Basis.exact`: computes
`(((2 * regSeed + 1) * regKey) &&& regMask) >>> regShift` into `regTmp`, preserving all other
registers and memory. -/
def mulShiftInline : Code .exact rLookup := ram_exact[
  regTmp ← regTwo * regSeed;
  regTmp ← regTmp + regOne;
  regTmp ← regTmp * regKey;
  regTmp ← regTmp &&& regMask;
  regTmp ← regTmp >>> regShift
]

/-- Nonempty-bucket secondary probe subprogram: reads `(secBits, secSeed)` from the bucket header
at `regAddr`, evaluates `mulShiftInline`, loads the secondary slot, and sets `regOut` to `1` iff
the slot equals `regKey + 1`. -/
def lookupNonemptyCode : Code .exact rLookup := ram_exact[
  regAddr ← regAddr + regOne;
  regShift ← *regAddr;
  regShift ← regW0 - regShift;
  regAddr ← regAddr + regOne;
  regSeed ← *regAddr;
  ⟪mulShiftInline⟫;
  regAddr ← regBase + regRelOff;
  regAddr ← regAddr + regTmp;
  regTmp ← *regAddr;
  regAddr ← regKey + regOne;
  if regTmp = regAddr then [
    regOut ← #1
  ] else [
    regOut ← #0
  ]
]

/-- Fixed `O(1)` Word-RAM FKS membership lookup program over `Basis.exact`, independent of `n`,
`w₀`, `M₀`, `base`, and `w`. Takes `(regBase, regKey)` and returns `1` or `0` in `regOut` without
modifying memory. -/
def lookupCode : Code .exact rLookup := ram_exact[
  regZero ← #0;
  regOne ← #1;
  regTwo ← #2;
  regThree ← #3;
  regW0 ← *regBase;
  regTmp ← regOne <<< regW0;
  if regKey < regTmp then [
    regMask ← regTmp - regOne;
    regAddr ← regBase + regOne;
    regShift ← *regAddr;
    regShift ← regW0 - regShift;
    regAddr ← regBase + regTwo;
    regSeed ← *regAddr;
    ⟪mulShiftInline⟫;
    regTmp ← regThree * regTmp;
    regAddr ← regBase + regThree;
    regAddr ← regAddr + regTmp;
    regRelOff ← *regAddr;
    if regRelOff = regZero then [
      regOut ← #0
    ] else [
      ⟪lookupNonemptyCode⟫
    ]
  ] else [
    regOut ← #0
  ]
]

/-- The fixed lookup program never reads the machine word width. -/
theorem lookupCode_not_readsWidth : ¬lookupCode.ReadsWidth := by decide

/-- Allocation-span routine (`base ← frontier; frontier ← frontier + space`) in 2 instructions. -/
def allocSpanCode : Code .exact rLookup := ram_exact[
  regBase ← regFrontier;
  regFrontier ← regFrontier + regW0
]

/-- Fresh setup routine on zeroed memory (`*base ← w₀`) storing `emptyTable w₀` in 1 instruction. -/
def initSetupCode : Code .exact rLookup := ram_exact[
  *regBase ← regThree
]

/-- Fixed relocatable `SubroutineCode .exact 15 2` for static FKS lookup
(`initParams = ![w₀, space]`, all registers caller-input so `persistentRegCount = 0`). -/
def subroutineCode : SubroutineCode .exact rLookup 2 where
  allocSpan := allocSpanCode
  initSetup := initSetupCode
  code := lookupCode
  frontierReg := regFrontier
  baseReg := regBase
  initParams := ![regThree, regW0]
  curReg := regTwo
  zeroReg := regZero
  oneReg := regOne
  incCur := .exactBin .add regTwo regTwo regOne
  input := fun _ => true
  output := regOut

/-! ### Exact execution proofs -/

/-- Exact 5-instruction execution of `mulShiftInline`, computing `multiplyShift w₀ M b x` in
`regTmp` without overflow whenever `0 < w₀` and `2 * w₀ ≤ w`. -/
theorem mulShiftInline_exec {w₀ M w : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (b : Fin (2 ^ (w₀ - 1))) (x : Fin (2 ^ w₀)) {d : Data rLookup}
    (h1 : d.regs regOne = 1) (h2 : d.regs regTwo = 2)
    (hb : d.regs regSeed = b.val) (hx : d.regs regKey = x.val)
    (hmask : d.regs regMask = 2 ^ w₀ - 1) (hshift : d.regs regShift = w₀ - M) :
    Exec w mulShiftInline d (d.set regTmp (multiplyShift w₀ M b x)) 5 := by
  have hb_lt : b.val < 2 ^ (w₀ - 1) := b.isLt
  have hx_lt : x.val < 2 ^ w₀ := x.isLt
  have h2b1 : 2 * b.val + 1 < 2 ^ w₀ := by
    have : 2 * 2 ^ (w₀ - 1) = 2 ^ w₀ := by rw [← pow_succ', Nat.sub_add_cancel hw₀]
    omega
  have hprod : (2 * b.val + 1) * x.val < 2 ^ w := by
    have hpow : 2 ^ w₀ * 2 ^ w₀ ≤ 2 ^ w := by
      rw [← pow_add, ← two_mul]; exact Nat.pow_le_pow_right two_pos hw
    exact lt_of_lt_of_le (Nat.mul_lt_mul'' h2b1 hx_lt) hpow
  have hfit_2b : Fits w (2 * b.val) := lt_of_lt_of_le (by omega)
    (Nat.pow_le_pow_right two_pos (show w₀ ≤ w by omega))
  have hfit_2b1 : Fits w (2 * b.val + 1) := lt_of_lt_of_le h2b1
    (Nat.pow_le_pow_right two_pos (show w₀ ≤ w by omega))
  have hfit_prod : Fits w ((2 * b.val + 1) * x.val) := hprod
  have hfit_low : Fits w (((2 * b.val + 1) * x.val) &&& (2 ^ w₀ - 1)) := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right two_pos (show w₀ ≤ w by omega))
  have hfit_res : Fits w ((((2 * b.val + 1) * x.val) &&& (2 ^ w₀ - 1)) >>> (w₀ - M)) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact hfit_low.of_le (Nat.div_le_self _ _)
  wram_exec [mulShiftInline, h1, h2, hb, hx, hmask, hshift]
  ext i : 2
  · fin_cases i <;>
      wram_simp [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, multiplyShift]
  · rfl

/-- Core execution helper when `key < 2 ^ w₀` and bucket `j = T.topHash x` is nonempty. -/
private theorem lookupNonemptyCode_wp {w₀ w base : ℕ}
    {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit_end : Fits w (base + T.wordSize keys))
    (hT : T.SecondaryInjective keys) (x : Fin (2 ^ w₀))
    {d : Data rLookup} (hstored : T.StoredAt keys base d.mem)
    (hne : (T.bucket keys (T.topHash x)).card ≠ 0)
    (hbase : d.regs regBase = base) (hkey : d.regs regKey = x.val)
    (h1 : d.regs regOne = 1) (h2 : d.regs regTwo = 2)
    (hw0 : d.regs regW0 = w₀) (hmask : d.regs regMask = 2 ^ w₀ - 1)
    (haddr : d.regs regAddr = base + 3 + 3 * (T.topHash x).val)
    (hrel : d.regs regRelOff = T.relOffset keys (T.topHash x)) :
    WP w lookupNonemptyCode d
      (fun y t => t ≤ 17 ∧ y.mem = d.mem ∧ y.regs regBase = base ∧ y.regs regKey = x.val ∧
        y.regs regOut = if x.val ∈ keySet keys then 1 else 0) := by
  set j := T.topHash x
  have hj : j.val < 2 ^ T.topBits := j.isLt
  have hhdr_le : headerSize T.topBits ≤ T.wordSize keys := T.headerSize_le_wordSize keys
  have hsecBits_le : T.secBits j ≤ w₀ := T.secBits_le j
  have hhdr_mem : ∀ r < 3,
      d.mem (base + 3 + 3 * j.val + r) = T.wordAt keys (3 + 3 * j.val + r) := by
    intro r hr
    have hlt : 3 + 3 * j.val + r < T.wordSize keys := by unfold headerSize at hhdr_le; omega
    have hst := hstored (3 + 3 * j.val + r) hlt
    rwa [show base + (3 + 3 * j.val + r) = base + 3 + 3 * j.val + r by omega] at hst
  have hmem_secBits : d.mem (base + 3 + 3 * j.val + 1) = T.secBits j := by
    rw [hhdr_mem 1 (by decide), T.wordAt_bucket_secBits, ite_eq_right hne]
  have hmem_secSeed : d.mem (base + 3 + 3 * j.val + 2) = (T.secSeed j).val := by
    rw [hhdr_mem 2 (by decide), T.wordAt_bucket_secSeed, ite_eq_right hne]
  have hfit_hdr1 : Fits w (base + 3 + 3 * j.val + 1) := by
    unfold headerSize at hhdr_le; exact hfit_end.of_le (by omega)
  have hfit_hdr2 : Fits w (base + 3 + 3 * j.val + 2) := by
    unfold headerSize at hhdr_le; exact hfit_end.of_le (by omega)
  have hfit_shift : Fits w (w₀ - T.secBits j) := by
    have : w₀ < 2 ^ w := lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by decide) (show w₀ < w by omega))
    exact Fits.of_le this (Nat.sub_le _ _)
  have hfit_0 : Fits w 0 := fits_zero w
  have hfit_1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have hfit_key1 : Fits w (x.val + 1) :=
    lt_of_le_of_lt x.isLt (Nat.pow_lt_pow_right (by decide) (show w₀ < w by omega))
  have hslot_lt : T.relOffset keys j + (T.secHash j x).val < T.wordSize keys := by
    have hle := T.relOffset_add_width_le_wordSize keys j
    rw [Table.width, ite_eq_right hne] at hle
    have hsec_lt := (T.secHash j x).isLt
    omega
  have hfit_block : Fits w (base + T.relOffset keys j) := hfit_end.of_le (by omega)
  have hfit_slot : Fits w (base + T.relOffset keys j + (T.secHash j x).val) :=
    hfit_end.of_le (by omega)
  have hslot_mem : d.mem (base + T.relOffset keys j + (T.secHash j x).val) =
      T.wordAt keys (T.relSlot keys x) := by
    have hst := hstored (T.relOffset keys j + (T.secHash j x).val) hslot_lt
    rwa [show base + (T.relOffset keys j + (T.secHash j x).val) =
      base + T.relOffset keys j + (T.secHash j x).val by omega] at hst
  wram_exec [lookupNonemptyCode, hbase, hkey, h1, h2, hw0, hmask, haddr, hrel,
    hmem_secBits, hmem_secSeed,
    show base + 3 + 3 * j.val + 1 + 1 = base + 3 + 3 * j.val + 2 by omega]
  refine WP.of_execWithin
    (mulShiftInline_exec (M := T.secBits j) hw₀ hw (T.secSeed j) x (by wram_simp [h1])
      (by wram_simp [h2]) (by wram_simp) (by wram_simp [hkey]) (by wram_simp [hmask])
      (by wram_simp)).within ?_
  wram_exec [hbase, hkey, h1, hrel,
    show multiplyShift w₀ (T.secBits j) (T.secSeed j) x = (T.secHash j x).val from rfl, hslot_mem]
  · have hmem_x : x.val ∈ keySet keys := by
      rw [mem_keySet_iff]
      exact T.mem_of_wordAt_eq_succ (T.headerSize_le_relSlot keys x) hc
    refine ⟨rfl, by wram_simp [hbase], by wram_simp [hkey], ?_⟩
    wram_simp [hmem_x]
  · have hnotmem_x : x.val ∉ keySet keys := by
      rw [mem_keySet_val_iff]
      intro hx
      exact hc (T.wordAt_relSlot hT hx)
    refine ⟨rfl, by wram_simp [hbase], by wram_simp [hkey], ?_⟩
    wram_simp [hnotmem_x]

/-- **Exact correctness and worst-case `O(1)` (`≤ 41`) instruction bound for `lookupCode`**:
given any secondary-injective Word-RAM FKS table `T` stored at `[base, base + T.wordSize keys)`
with `0 < w₀`, `2 * w₀ ≤ w`, and `Fits w (base + T.wordSize keys)`, `lookupCode` runs in at most
`41` `Basis.exact` instructions on ANY natural-number query `key` (including `0`, `2 ^ w₀ - 1`, and
out-of-universe keys `≥ 2 ^ w₀`), preserves memory and `(regBase, regKey)`, and returns `1` in
`regOut` iff `key ∈ keySet keys`. -/
theorem lookupCode_execWithin {w₀ w base key : ℕ}
    {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hfit_end : Fits w (base + T.wordSize keys))
    (hT : T.SecondaryInjective keys)
    {d : Data rLookup}
    (hstored : T.StoredAt keys base d.mem)
    (hbase : d.regs regBase = base)
    (hkey : d.regs regKey = key) :
    ∃ y, ExecWithin w lookupCode d y lookupTime ∧
      y.mem = d.mem ∧
      y.regs regBase = base ∧
      y.regs regKey = key ∧
      y.regs regOut = if key ∈ keySet keys then 1 else 0 := by
  have h6 : 6 ≤ T.wordSize keys := T.six_le_wordSize keys
  have hhdr_le : headerSize T.topBits ≤ T.wordSize keys := T.headerSize_le_wordSize keys
  have hfit_0 : Fits w 0 := fits_zero w
  have hfit_1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have hfit_2 : Fits w 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right two_pos (by omega))
  have hfit_3 : Fits w 3 := lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
    (Nat.pow_le_pow_right two_pos (by omega))
  have hfit_limit : Fits w (1 <<< w₀) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hfit_mask : Fits w (1 <<< w₀ - 1) := hfit_limit.of_le (Nat.sub_le _ _)
  have h1_le_limit : 1 ≤ 1 <<< w₀ := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow
  have hmem0 : d.mem base = w₀ := by
    simpa only [add_zero, Table.wordAt_zero] using hstored 0 (by omega)
  have hmem1 : d.mem (base + 1) = T.topBits := hstored 1 (by omega)
  have hmem2 : d.mem (base + 2) = T.topSeed.val := hstored 2 (by omega)
  have hfit_b1 : Fits w (base + 1) := hfit_end.of_le (by omega)
  have hfit_b2 : Fits w (base + 2) := hfit_end.of_le (by omega)
  have hfit_b3 : Fits w (base + 3) := hfit_end.of_le (by omega)
  have htop_le : T.topBits ≤ w₀ := T.topBits_le
  have hfit_topShift : Fits w (w₀ - T.topBits) := by
    have : w₀ < 2 ^ w := lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by decide) (show w₀ < w by omega))
    exact Fits.of_le this (Nat.sub_le _ _)
  refine WP.exists_execWithin ?_
  wram_exec [lookupCode, hbase, hkey, hmem0, hmem1, hmem2]
  · have hkey_lt : key < 2 ^ w₀ := by rwa [Nat.shiftLeft_eq, one_mul] at hc
    let x : Fin (2 ^ w₀) := ⟨key, hkey_lt⟩
    set j := T.topHash x
    have hj : j.val < 2 ^ T.topBits := j.isLt
    have hfit_3j : Fits w (3 * j.val) := by
      unfold headerSize at hhdr_le; exact hfit_end.of_le (by omega)
    have hfit_hdr : Fits w (base + 3 + 3 * j.val) := by
      unfold headerSize at hhdr_le; exact hfit_end.of_le (by omega)
    have hmem_rel : d.mem (base + 3 + 3 * j.val) =
        if (T.bucket keys j).card = 0 then 0 else T.relOffset keys j := by
      have hlt : 3 + 3 * j.val < T.wordSize keys := by unfold headerSize at hhdr_le; omega
      have hst := hstored (3 + 3 * j.val) hlt
      rw [show base + (3 + 3 * j.val) = base + 3 + 3 * j.val by omega] at hst
      rw [hst, T.wordAt_bucket_relOffset]
    refine WP.of_execWithin
      (mulShiftInline_exec (M := T.topBits) hw₀ hw T.topSeed x (by wram_simp) (by wram_simp)
        (by wram_simp) (by wram_simp [hkey]; rfl)
        (by wram_simp [Nat.shiftLeft_eq, one_mul]) (by wram_simp)).within ?_
    wram_exec [hbase, hmem_rel, show multiplyShift w₀ T.topBits T.topSeed x = j.val from rfl]
    · have hcard0 : (T.bucket keys j).card = 0 := by
        by_contra hne
        rw [ite_eq_right hne] at hc
        exact (T.relOffset_pos keys j).ne' hc
      have hnotmem : key ∉ keySet keys := by
        rw [show key = x.val from rfl, mem_keySet_val_iff]
        intro hx
        have hpos : 0 < (T.bucket keys j).card :=
          Finset.card_pos.mpr ⟨x, Table.mem_bucket.mpr ⟨hx, rfl⟩⟩
        omega
      refine ⟨rfl, by wram_simp [hbase], by wram_simp [hkey], ?_⟩
      wram_simp [hnotmem]
    · have hne : (T.bucket keys j).card ≠ 0 := by
        intro h0; rw [ite_eq_left h0] at hc; exact hc rfl
      refine WP.mono (lookupNonemptyCode_wp hw₀ hw hfit_end hT x hstored hne
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        fun y t ⟨ht, hmem, hb', hk', hout⟩ =>
          ⟨by dsimp only [lookupTime]; omega, hmem, hb', hk', hout⟩
      · wram_simp [hbase]
      · wram_simp [hkey]; rfl
      · wram_simp
      · wram_simp
      · wram_simp
      · wram_simp [Nat.shiftLeft_eq, one_mul]
      · wram_simp; rfl
      · wram_simp [hne]; rfl
  · have hnotmem : key ∉ keySet keys := by
      rw [mem_keySet_iff]
      rintro ⟨x, _, rfl⟩
      rw [Nat.shiftLeft_eq, one_mul] at hc
      exact hc x.isLt
    refine ⟨rfl, by wram_simp [hbase], by wram_simp [hkey], ?_⟩
    wram_simp [hnotmem]

/-- Standard-basis execution corollary for `lookupCode.toStandard` (`≤ 41` instructions). -/
theorem lookupCode_toStandard_execWithin {w₀ w base key : ℕ}
    {T : Table w₀} {keys : List (Fin (2 ^ w₀))}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hfit_end : Fits w (base + T.wordSize keys))
    (hT : T.SecondaryInjective keys)
    {d : Data rLookup}
    (hstored : T.StoredAt keys base d.mem)
    (hbase : d.regs regBase = base)
    (hkey : d.regs regKey = key) :
    ∃ y, ExecWithin w (lookupCode.mapSimulates .exactStandard) d y lookupTime ∧
      y.mem = d.mem ∧
      y.regs regBase = base ∧
      y.regs regKey = key ∧
      y.regs regOut = if key ∈ keySet keys then 1 else 0 := by
  obtain ⟨y, he, hmem, hb, hk, hout⟩ :=
    lookupCode_execWithin hw₀ hw hfit_end hT hstored hbase hkey
  exact ⟨y, he.mapSimulates .exactStandard, hmem, hb, hk, hout⟩

/-! ### `WordRAM.StateTransitionImpl` and standalone `DynamicCertificate` -/

/-- Concrete Word-RAM representation invariant for `staticMemberSpec w`: machine state `x` is
`w`-bounded and `[base, base + space)` stores a secondary-injective FKS table for `s`. -/
def Rep (w₀ w base space : ℕ) (s : Finset ℕ) (x : Data rLookup) : Prop :=
  x.Bounded w ∧
    ∃ (T : Table w₀) (keys : List (Fin (2 ^ w₀))),
      T.SecondaryInjective keys ∧
      T.wordSize keys ≤ space ∧
      T.StoredAt keys base x.mem ∧
      keySet keys = s

/-- Register encoding delivering `(base, key)` into `(regBase, regKey)`. -/
def encode (base : ℕ) : Query → Fin rLookup → ℕ
  | .member key, i =>
    if i = regBase then base
    else if i = regKey then key
    else 0

/-- Inline argument-matching predicate reading `(base, key)` from `(regBase, regKey)`. -/
def argMatch (base : ℕ) : Query → (Fin rLookup → ℕ) → Prop
  | .member key, regs => regs regBase = base ∧ regs regKey = key

/-- Canonical Boolean decoder reading `0`/`1` from `regOut`. -/
def decode : Query → (Fin rLookup → ℕ) → Option Bool
  | .member _, regs =>
    if regs regOut = 0 then some false
    else if regs regOut = 1 then some true
    else none

/-- Certified `WordRAM.StateTransitionImpl` over `Basis.exact` for the fixed FKS lookup subroutine
at word width `w`, universe width `w₀`, base address `base`, and footprint `space ≥ 6`. -/
def impl {w₀ w base space : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hspace : 6 ≤ space) (hfit_end : Fits w (base + space)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl
      subroutineCode (staticMemberSpec w) w base ![w₀, space] ∅ :=
  Cslib.DataStructure.WordRAM.StateTransitionImpl.ofFn
    (space := space) (spanTime := 2) (setupTime := 1) (initPotential := 0)
    (charge := fun _ _ => lookupTime)
    (rep := Rep w₀ w base space)
    (potential := fun _ => 0)
    (encode := encode base)
    (argMatch := argMatch base)
    (decode := decode)
    (bounded := fun hr => hr.1)
    (arguments_fit := by
      intro _ o hv i _
      cases o with
      | member key =>
        dsimp only [encode]
        split_ifs
        · exact hfit_end.of_le (Nat.le_add_right _ _)
        · exact hv
        · exact fits_zero w)
    (encode_matches := fun o _ => by
      cases o with
      | member key =>
        simp [argMatch, encode, subroutineCode])
    (rep_supported := fun _ hmem hbdd ⟨_, T, keys, hT, hsz, hst, hs⟩ =>
      ⟨hbdd, T, keys, hT, hsz, fun off hoff => by
        have hfp : base + off ∈ (Block.mk base space).footprint := by
          simp only [Block.mem_footprint, Block.Owns]; omega
        exact (hmem (base + off) hfp).trans (hst off hoff), hs⟩)
    (potential_supported := fun _ _ _ => rfl)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j <;> decide)
    (incCur_eval := fun {x} h1 hfit => by
      change x.regs regOne = 1 at h1
      change Fits w (x.regs regTwo + 1) at hfit
      change (BinOp.add.evalExact (x.regs regTwo) (x.regs regOne)).bind
        (Data.put w x regTwo) = some (x.set regTwo (x.regs regTwo + 1))
      rw [BinOp.evalExact, h1, Option.bind_some, Data.put_of_fits hfit])
    (span_exec := fun {x} _ hfr hpar => by
      have hfr' : x.regs regFrontier = base := hfr
      have hpar0 : x.regs regThree = w₀ := hpar 0
      have hpar1 : x.regs regW0 = space := hpar 1
      refine WP.exists_execWithin ?_
      change WP w allocSpanCode x _
      wram_exec [allocSpanCode, hfr', hpar1]
      refine ⟨rfl, by wram_simp, by wram_simp, fun j => ?_⟩
      fin_cases j
      · simp [subroutineCode, regBase, regFrontier, regThree, hpar0]
      · simp [subroutineCode, regBase, regFrontier, regW0, hpar1])
    (setup_exec := fun {x₁} hbdd₁ hb₁ hfr₁ hpar₁ hzero => by
      have hb₁' : x₁.regs regBase = base := hb₁
      have hfr₁' : x₁.regs regFrontier = base + space := hfr₁
      have hpar0 : x₁.regs regThree = w₀ := hpar₁ 0
      refine WP.exists_execWithin (WP.bounded hbdd₁ ?_)
      change WP w initSetupCode x₁ _
      wram_exec [initSetupCode, hb₁', hpar0]
      refine fun hbdd => ⟨le_rfl, hfr₁, ?_, le_rfl, ?_⟩
      · refine ⟨hbdd, Table.emptyTable w₀, [], (Table.emptyTable_valid w₀).secondaryInjective,
          by rw [Table.emptyTable_wordSize]; exact hspace, ?_, keySet_nil w₀⟩
        refine Table.emptyTable_storedAt_of_zero (by wram_simp) fun off hpos hlt => ?_
        rw [show (x₁.write base w₀).mem (base + off) = x₁.mem (base + off) from
          Data.write_mem_of_ne (by omega) w₀]
        exact hzero (base + off) (by simp only [Block.mem_footprint, Block.Owns]; omega)
      · intro a ha
        have hne : a ≠ base := by
          intro h; subst h
          exact ha (by simp only [Block.mem_footprint, Block.Owns]; omega)
        exact Data.write_mem_of_ne hne w₀)
    (step_exec := fun {s x} o hr _ harg => by
      cases o with
      | member key =>
        obtain ⟨hbdd, T, keys, hT, hsz, hst, rfl⟩ := hr
        obtain ⟨y, ⟨n, hn, he⟩, hmem, hb', hk', hout⟩ :=
          lookupCode_execWithin hw₀ hw (hfit_end.of_le (by omega)) hT hst harg.1 harg.2
        refine ⟨y, n, he, ?_, ⟨he.bounded hbdd, T, keys, hT, hsz, hmem ▸ hst, rfl⟩,
          hmem ▸ Modifies.refl _ _, by omega⟩
        dsimp only [decode, staticMemberSpec, StateTransitionSpec.stepFn, StateTransitionSpec.ofFn]
        rw [hout]
        by_cases hmem_k : key ∈ keySet keys <;> simp [hmem_k])

/-- Standard-basis `WordRAM.StateTransitionImpl`, lifted from `Basis.exact`. -/
abbrev implStandard {w₀ w base space : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hspace : 6 ≤ space) (hfit_end : Fits w (base + space)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl
      subroutineCode.toStandard (staticMemberSpec w) w base ![w₀, space] ∅ :=
  (impl hw₀ hw hspace hfit_end).toStandard

/-- Paid 1-instruction canonical Boolean recoding for standalone `DynamicProgram` projection. -/
def recoding {w₀ w base space : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hspace : 6 ≤ space) (hfit_end : Fits w (base + space)) :
    NativeResultRecoding (staticMemberSpec w).Result .standard rLookup w
      (implStandard hw₀ hw hspace hfit_end).decode
      (implStandard hw₀ hw hspace hfit_end).rep
      (implStandard hw₀ hw hspace hfit_end).potential :=
  NativeResultRecoding.ofCanonical regOut (fun _ => regOut) (fun _ => .bool) (fun _ => rfl)
    fun {_ x} o a _ hd => by
      cases o with
      | member _ =>
        dsimp only [implStandard, Cslib.DataStructure.WordRAM.StateTransitionImpl.toStandard,
          Cslib.DataStructure.WordRAM.StateTransitionImpl.mapSimulates,
          SubroutineBase.mapSimulates, impl, decode] at hd
        simpa [ResultType.decode] using hd

/-- Standalone `DynamicCertificate` over `Basis.standard` for fixed FKS static membership. -/
def certificate {w₀ w base space : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hspace : 6 ≤ space) (hfit_end : Fits w (base + space)) :
    DynamicCertificate (D := staticMemberSpec w)
      ((implStandard hw₀ hw hspace hfit_end).toDynamicProgram
        (recoding hw₀ hw hspace hfit_end)) w :=
  (implStandard hw₀ hw hspace hfit_end).toCertificate
    (recoding hw₀ hw hspace hfit_end) (fun _ _ _ _ => trivial)

/-- **Worst-case `O(1)` (`43` instructions) `DynamicCertificate` bound** over `Basis.standard`
(41 lookup instructions + 1 canonical recoding copy + 1 terminal `halt`). -/
theorem instruction_bound {w₀ w base space : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hspace : 6 ≤ space) (hfit_end : Fits w (base + space)) :
    DataStructure.Bound (certificate hw₀ hw hspace hfit_end).impl
      DynamicProgram.OperationTrace.instructions (fun _ _ => lookupTime + 2) :=
  (implStandard hw₀ hw hspace hfit_end).toBound
    (recoding hw₀ hw hspace hfit_end) (fun _ _ _ _ => trivial) (fun _ => rfl)

/-- Any admissible adaptive client executing membership queries from any represented static key set
`s` (`Rep w₀ w base space s x`) returns `(staticMemberSpec w).clientResult s p` in at most
`history.length * (lookupTime + 2)` Word-RAM instructions. -/
theorem client_spec {w₀ w base space : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (hspace : 6 ≤ space) (hfit_end : Fits w (base + space))
    {β : Type*} (p : (staticMemberSpec w).Client β) {s : Finset ℕ} {x : Data rLookup}
    (hr : Rep w₀ w base space s x)
    (hv : (staticMemberSpec w).ValidHistory s ((staticMemberSpec w).clientHistory s p)) :
    ∃ y traces,
      DataStructure.Executes
        (((implStandard hw₀ hw hspace hfit_end).toDynamicProgram
          (recoding hw₀ hw hspace hfit_end)).ExecOp w)
        p x ((staticMemberSpec w).clientResult s p) y traces ∧
      Rep w₀ w base space ((staticMemberSpec w).clientState s p) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((staticMemberSpec w).clientHistory s p).length * (lookupTime + 2) := by
  obtain ⟨y, traces, he, hy, htot⟩ :=
    (implStandard hw₀ hw hspace hfit_end).run_client_bound
      (recoding hw₀ hw hspace hfit_end) (fun _ _ _ _ => trivial) (fun _ => rfl) p hr hv
  refine ⟨y, traces, he, hy, htot.trans_eq ?_⟩
  have hconst : ∀ (st : Finset ℕ) (os : List Query),
      (staticMemberSpec w).totalCost (fun _ _ => lookupTime + 1 + 1) st os =
        os.length * (lookupTime + 2) := by
    intro st os
    induction os generalizing st with
    | nil => rfl
    | cons o os ih =>
      simp only [StateTransitionSpec.totalCost_cons, ih, List.length_cons, Nat.add_mul, one_mul]
      omega
  exact hconst s ((staticMemberSpec w).clientHistory s p)

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
