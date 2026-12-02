/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Lookup
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Deterministic Word-RAM building blocks for FKS perfect hashing construction

This file implements the fixed exact-basis deterministic subroutines used by the randomized
Word-RAM Fredman–Komlós–Szemerédi (FKS) table builder ([FredmanKomlosSzemeredi1984],
[CLRS2009], Section 11.5) with Dietzfelbinger's 1-word multiply-shift family
[DietzfelbingerHagerupKatajainenPenttonen1997]:

* `mulShiftBuild`: embeds `mulShiftInline` (`5` instructions) into the `rBuild = 26` register
  file via `Fin.castLE` without duplicating code.
* `zeroRangeCode`: zeroes a contiguous slice `[dst, dst + len)` in `≤ 5 * len + 3` instructions.
* `clog2CapCode`: computes `M = min w₀ ⌈log₂ target⌉` and `2 ^ M` in `≤ 8 * M + 13` instructions.
* `countBucketsCode`, `checkSumSqCode`, `countAndCheckCode`: counts top-level bucket sizes and
  checks `∑ b_j² ≤ 4 * n` in `O(n)` instructions without overflowing `w` bits on large buckets
  (guarding `b_j² ≤ rem` via exact division `b_j ≤ rem / b_j`).
* `prefixSumsCode`, `scatterKeysCode`: computes bucket start offsets and scatters keys into
  contiguous bucket slices `scattered[starts[j] .. starts[j] + counts[j] - 1]` in `O(n)`
  instructions.
* `secTryInsertCode`: zeroes a secondary block of width `2 ^ M_j`, attempts to insert bucket `j`'s
  keys as `x + 1`, and reports `bOk = 1` iff the secondary hash is injective on the bucket.

All subroutines operate on a single contiguous footprint `[outBase, outBase + buildSpace n)`
(`buildSpace n = 41 * n + 9` words: `28 * n + 6` for the output table plus `13 * n + 3` scratch
words) and leave memory outside their target slice untouched.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildSpace`, `rBuild`: linear total
  table-plus-workspace footprint (`41 * n + 9`) and builder register count (`26`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.mulShiftBuild`, `zeroRangeCode`,
  `clog2CapCode`, `countBucketsCode`, `checkSumSqCode`, `countAndCheckCode`, `prefixSumsCode`,
  `scatterKeysCode`, `secTryInsertCode`: fixed exact-basis deterministic construction subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.clog2CapCode_execWithin`:
  exact execution spec for `clog2CapCode` (`M = min w₀ ⌈log₂ target⌉` and `2 ^ M`).
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.checkSumSqCode_execWithin`,
  `countAndCheckCode_execWithin`: exact bucket counting and overflow-safe `∑ b_j² ≤ 4 * n`
  verification in `O(m₀ + n)` steps.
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

@[expose] public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Finset Cslib.WordRAM Cslib.Probability
open scoped Cslib.WordRAM

/-- Total contiguous words at `[outBase, outBase + buildSpace n)` used during FKS construction:
`spaceBound n = 28 * n + 6` for the final table plus `13 * n + 3` words of scratch workspace
(`counts`, `starts`, `cursor`, `scattered`). -/
def buildSpace (n : ℕ) : ℕ :=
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

/-- `multiplyShift w₀ M b x` takes values strictly below `2 ^ M` whenever `M ≤ w₀`. -/
theorem multiplyShift_lt_two_pow {w₀ M : ℕ} (hM : M ≤ w₀)
    (b : Fin (2 ^ (w₀ - 1))) (x : Fin (2 ^ w₀)) :
    multiplyShift w₀ M b x < 2 ^ M :=
  Nat.div_lt_of_lt_mul <| by
    rw [← pow_add, Nat.sub_add_cancel hM]
    exact Nat.mod_lt _ (by positivity)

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

/-- Summing the bucket sizes `|(L.filter (f · = j))|` over `j < m` recovers `L.length` whenever
every element of `L` maps into `[0, m)`. -/
theorem sum_filter_length_range {α : Type*} (L : List α) {m : ℕ} (f : α → ℕ)
    (hf : ∀ x ∈ L, f x < m) :
    ∑ j ∈ Finset.range m, (L.filter (fun x => decide (f x = j))).length = L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hfa : f a < m := hf a List.mem_cons_self
    have htl := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have hterm : ∀ j ∈ Finset.range m,
        ((a :: tl).filter (fun x => decide (f x = j))).length =
          (if f a = j then 1 else 0) + (tl.filter (fun x => decide (f x = j))).length := by
      intro j _
      by_cases h : f a = j <;> simp [h, Nat.add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, htl]
    have h1 : ∑ j ∈ Finset.range m, (if f a = j then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hfa)]
    rw [h1, List.length_cons, Nat.add_comm]

/-! ### Embedded 5-instruction multiply-shift hash (`mulShiftBuild`) -/

/-- Exact-basis 5-instruction multiply-shift hash in `Fin rBuild`, reusing `mulShiftInline` via
`Fin.castLE`. -/
def mulShiftBuild : Code .exact rBuild :=
  mulShiftInline.rename (Fin.castLE (by decide : rLookup ≤ rBuild))

/-- Exact 5-instruction execution of `mulShiftBuild`, placing `multiplyShift w₀ M b x` in `bTmp`
while preserving all other registers and memory. -/
private theorem mulShiftBuild_exec {w₀ M w : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (b : Fin (2 ^ (w₀ - 1))) (x : Fin (2 ^ w₀)) {d : Data rBuild}
    (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hb : d.regs bSeed = b.val) (hx : d.regs bKey = x.val)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M) :
    Exec w mulShiftBuild d (d.set bTmp (multiplyShift w₀ M b x)) 5 := by
  have hf : Function.Injective (Fin.castLE (by decide : rLookup ≤ rBuild)) := Fin.castLE_injective _
  have he := (mulShiftInline_exec (M := M) (d := d.comap (Fin.castLE (by decide))) hw₀ hw b x
    h1 h2 hb hx hmask hshift).rename hf
  rwa [Data.extend_set hf, Data.extend_comap hf] at he

/-! ### Contiguous zero-fill (`zeroRangeCode`) -/

/-- Zero `d.regs bTmp` consecutive words starting at `d.regs bKey` in `≤ 5 * len + 3` instructions.
Writes only `bI`, `bAddr`, and memory in `[dst, dst + len)`. -/
def zeroRangeCode : Code .exact rBuild :=
  ram_exact[
    bI ← #0;
    while bI < bTmp do [
      bAddr ← bKey + bI;
      *bAddr ← bZero;
      bI ← bI + bOne
    ]
  ]

/-- Exact execution and frame preservation of `zeroRangeCode` (`≤ 5 * len + 3` instructions). -/
private theorem zeroRangeCode_execWithin {w dst len : ℕ} (hfit : Fits w (dst + len))
    {d : Data rBuild} (hdst : d.regs bKey = dst) (hlen : d.regs bTmp = len)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) :
    ∃ y, ExecWithin w zeroRangeCode d y (5 * len + 3) ∧
      (∀ r, r ≠ bI → r ≠ bAddr → y.regs r = d.regs r) ∧
      (∀ a, dst ≤ a → a < dst + len → y.mem a = 0) ∧
      (∀ a, a < dst ∨ dst + len ≤ a → y.mem a = d.mem a) := by
  let I : Data rBuild → Prop := fun u =>
    u.regs bI ≤ len ∧
    (∀ r, r ≠ bI → r ≠ bAddr → u.regs r = d.regs r) ∧
    (∀ a, dst ≤ a → a < dst + u.regs bI → u.mem a = 0) ∧
    (∀ a, a < dst ∨ dst + u.regs bI ≤ a → u.mem a = d.mem a)
  have hinit : ExecWithin w (ram_exact[bI ← #0] : Code .exact rBuild) d (d.set bI 0) 1 :=
    (Exec.const (fits_zero w)).within
  have hI0 : I (d.set bI 0) :=
    ⟨Nat.zero_le _, fun r hr _ => by simp [hr], fun _ _ h => by simp at h; omega, fun _ _ => rfl⟩
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt bI bTmp)
    (body := (ram_exact[bAddr ← bKey + bI; *bAddr ← bZero; bI ← bI + bOne] : Code .exact rBuild))
    I (fun u => len - u.regs bI) (T := 3) (fun u hu hc => by
      obtain ⟨hle, hregs, hzero, hframe⟩ := hu
      have hkey := (hregs bKey (by decide) (by decide)).trans hdst
      have htmp := (hregs bTmp (by decide) (by decide)).trans hlen
      have hu0 := (hregs bZero (by decide) (by decide)).trans h0
      have hu1 := (hregs bOne (by decide) (by decide)).trans h1
      have hlt : u.regs bI < len := by simpa [Cond.Holds, htmp] using hc
      refine WP.exists_execWithin ?_
      wram_exec [hkey, hu0, hu1]
      refine ⟨⟨by wram_simp; omega, fun r h1' h2' => by wram_simp [h1', h2', hregs r h1' h2'],
        fun a ha1 ha2 => ?_, fun a ha => ?_⟩, by wram_simp; omega⟩
      · by_cases hcur : a = dst + u.regs bI
        · subst hcur; wram_simp
        · wram_simp [hcur]; exact hzero a ha1 (by wram_simp at ha2; omega)
      · have hne : a ≠ dst + u.regs bI := by wram_simp at ha; omega
        wram_simp [hne]; exact hframe a (by wram_simp at ha; omega)) hI0
  obtain ⟨y, hy, ⟨_, hregs, hzero, hframe⟩, hnotc⟩ := hloop
  have hi_eq : y.regs bI = len := by
    have htmp := (hregs bTmp (by decide) (by decide)).trans hlen
    have : ¬(y.regs bI < len) := by simpa [Cond.Holds, htmp] using hnotc
    omega
  refine ⟨y, (hinit.seq hy).mono (by simp [Data.set_regs]; omega), hregs,
    fun a ha1 ha2 => hzero a ha1 (hi_eq ▸ ha2), fun a ha => hframe a (hi_eq ▸ ha)⟩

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

private theorem clog2CapBody_step {w w₀ target : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (htarg : target = 0 ∨ Fits w (2 * target)) {d u : Data rBuild}
    (hw0 : d.regs bW0 = w₀) (ht : d.regs bTmp = target) (h1 : d.regs bOne = 1)
    (hle : u.regs bSecBits ≤ min w₀ (Nat.clog 2 target))
    (hpow : u.regs bWidth = 2 ^ u.regs bSecBits) (hok0 : u.regs bOk = 0) (humem : u.mem = d.mem)
    (huregs : ∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bOk → u.regs r = d.regs r) :
    let M := min w₀ (Nat.clog 2 target)
    ∃ v, ExecWithin w
        (ram_exact[
          if bSecBits < bW0 then [
            if bWidth < bTmp then [
              bWidth ← bWidth + bWidth; bSecBits ← bSecBits + bOne
            ] else [ bOk ← #1 ]
          ] else [ bOk ← #1 ]] : Code .exact rBuild) u v 6 ∧
      v.regs bSecBits ≤ M ∧ v.regs bWidth = 2 ^ v.regs bSecBits ∧
      (v.regs bOk = 0 ∨ (v.regs bOk = 1 ∧ v.regs bSecBits = M)) ∧ v.mem = d.mem ∧
      (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bOk → v.regs r = d.regs r) ∧
      ((M - v.regs bSecBits) + if v.regs bOk = 0 then 1 else 0) <
        ((M - u.regs bSecBits) + if u.regs bOk = 0 then 1 else 0) := by
  intro M
  have hlt_iff : ∀ k, k < M ↔ k < w₀ ∧ 2 ^ k < target := fun k => by
    simp only [M, lt_min_iff, Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
  have huw0 := (huregs bW0 (by decide) (by decide) (by decide)).trans hw0
  have hut := (huregs bTmp (by decide) (by decide) (by decide)).trans ht
  have hu1 := (huregs bOne (by decide) (by decide) (by decide)).trans h1
  have hfit_dbl : 2 ^ u.regs bSecBits < target →
      Fits w (2 ^ u.regs bSecBits + 2 ^ u.regs bSecBits) := fun hlt => by
    rcases htarg with rfl | hf
    · omega
    · exact hf.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [huw0, hut, hu1, hpow]
  · have hltM : u.regs bSecBits < M := (hlt_iff _).mpr ⟨by assumption, by assumption⟩
    refine ⟨by wram_simp; omega, by wram_simp [pow_succ]; omega,
      Or.inl (by wram_simp [hok0]), humem,
      fun r h1' h2' h3' => by wram_simp [h1', h2', h3', huregs r h1' h2' h3'],
      by wram_simp [hok0]; omega⟩
  · have heqM : u.regs bSecBits = M :=
      le_antisymm hle (not_lt.mp fun h => absurd ((hlt_iff _).mp h).2 ‹_›)
    refine ⟨by wram_simp [heqM]; exact le_rfl, by wram_simp [hpow],
      Or.inr ⟨by wram_simp, by wram_simp [heqM]⟩, humem,
      fun r h1' h2' h3' => by wram_simp [h1', h2', h3', huregs r h1' h2' h3'],
      by wram_simp [hok0, heqM]⟩
  · have heqM : u.regs bSecBits = M :=
      le_antisymm hle (not_lt.mp fun h => absurd ((hlt_iff _).mp h).1 ‹_›)
    refine ⟨by wram_simp [heqM]; exact le_rfl, by wram_simp [hpow],
      Or.inr ⟨by wram_simp, by wram_simp [heqM]⟩, humem,
      fun r h1' h2' h3' => by wram_simp [h1', h2', h3', huregs r h1' h2' h3'],
      by wram_simp [hok0, heqM]⟩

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
  have hinit : ∃ u₀, ExecWithin w
      (ram_exact[bSecBits ← #0; bWidth ← #1; bOk ← #0] : Code .exact rBuild) d u₀ 3 ∧
      u₀.regs bSecBits = 0 ∧ u₀.regs bWidth = 1 ∧ u₀.regs bOk = 0 ∧ u₀.mem = d.mem ∧
      (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bOk → u₀.regs r = d.regs r) := by
    refine WP.exists_execWithin ?_
    wram_exec []
    exact ⟨by wram_simp, by wram_simp, by wram_simp, rfl,
      fun r h1' h2' h3' => by wram_simp [h1', h2', h3']⟩
  obtain ⟨u₀, hu₀, hM0, hW0, hOk0, hmem0, hregs0⟩ := hinit
  let I : Data rBuild → Prop := fun u =>
    u.regs bSecBits ≤ M ∧ u.regs bWidth = 2 ^ u.regs bSecBits ∧
    (u.regs bOk = 0 ∨ (u.regs bOk = 1 ∧ u.regs bSecBits = M)) ∧
    u.mem = d.mem ∧ (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bOk → u.regs r = d.regs r)
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .eq bOk bZero)
    (body := (ram_exact[
      if bSecBits < bW0 then [
        if bWidth < bTmp then [
          bWidth ← bWidth + bWidth; bSecBits ← bSecBits + bOne
        ] else [ bOk ← #1 ]
      ] else [ bOk ← #1 ]] : Code .exact rBuild))
    I (fun u => (M - u.regs bSecBits) + if u.regs bOk = 0 then 1 else 0) (T := 6) (fun u hu hc => by
      obtain ⟨hle, hpow, _, humem, huregs⟩ := hu
      have hu0 := (huregs bZero (by decide) (by decide) (by decide)).trans h0
      have hok0 : u.regs bOk = 0 := by simpa [Cond.Holds, hu0] using hc
      obtain ⟨v, hv, h1', h2', h3', h4', h5', h6'⟩ :=
        clog2CapBody_step hw₀ hw htarg hw0 ht h1 hle hpow hok0 humem huregs
      exact ⟨v, hv, ⟨h1', h2', h3', h4', h5'⟩, h6'⟩)
    ⟨by omega, by simp [hM0, hW0], Or.inl hOk0, hmem0, hregs0⟩
  obtain ⟨y, hy, ⟨_, hpow, hok, hymem, hyregs⟩, hnotc⟩ := hloop
  have hy0 := (hyregs bZero (by decide) (by decide) (by decide)).trans h0
  have hyok : y.regs bOk ≠ 0 := by simpa [Cond.Holds, hy0] using hnotc
  rcases hok with h | ⟨_, hMeq⟩
  · exact absurd h hyok
  · exact ⟨y, (hu₀.seq hy).mono (by simp [hM0, hOk0]; omega), hMeq, hMeq ▸ hpow, hymem, hyregs⟩

/-! ### Bucket counting and overflow-safe `∑ b_j² ≤ 4 n` check -/

/-- Zero `counts[0..m₀-1]` at `workBase` and tally bucket sizes of `keys[0..n-1]` under
`multiplyShift w₀ M₀ seed`. Runs in `≤ 5 * m₀ + 14 * n + 8` instructions. -/
def countBucketsCode : Code .exact rBuild :=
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

private theorem countBucketsBody_step {w w₀ M₀ inBase workBase : ℕ}
    (hw₀ : 0 < w₀) (hM₀ : M₀ ≤ w₀) (hw : 2 * w₀ ≤ w)
    (seed : Fin (2 ^ (w₀ - 1))) (keys : List (Fin (2 ^ w₀)))
    (hfit_in : Fits w (inBase + keys.length)) (hfit_work : Fits w (workBase + 2 ^ M₀))
    (hdisj : inBase + keys.length ≤ workBase ∨ workBase + 2 ^ M₀ ≤ inBase)
    {d u : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), d.mem (inBase + i) = keys[i].val)
    (hin : d.regs bIn = inBase) (hwork : d.regs bWork = workBase)
    (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M₀)
    (hseed : d.regs bSeed = seed.val)
    (hlt : u.regs bI < keys.length)
    (hregs : ∀ r, r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → u.regs r = d.regs r)
    (hcnt : ∀ j < 2 ^ M₀, u.mem (workBase + j) =
      ((keys.take (u.regs bI)).filter
        (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length)
    (hframe : ∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → u.mem a = d.mem a) :
    ∃ v, ExecWithin w
        (ram_exact[
          bAddr ← bIn + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
          bAddr ← bWork + bTmp; bTmp ← *bAddr; bTmp ← bTmp + bOne; *bAddr ← bTmp;
          bI ← bI + bOne] : Code .exact rBuild) u v 12 ∧
      v.regs bI = u.regs bI + 1 ∧
      (∀ r, r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → v.regs r = d.regs r) ∧
      (∀ j < 2 ^ M₀, v.mem (workBase + j) =
        ((keys.take (v.regs bI)).filter
          (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
      (∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → v.mem a = d.mem a) := by
  let x := keys[u.regs bI]'hlt
  have hmem_x : u.mem (inBase + u.regs bI) = x.val := (hframe _ (by omega)).trans (hkeys _ hlt)
  have hhj : multiplyShift w₀ M₀ seed x < 2 ^ M₀ := multiplyShift_lt_two_pow hM₀ seed x
  have hcnt_lt : u.mem (workBase + multiplyShift w₀ M₀ seed x) < keys.length := by
    rw [hcnt _ hhj]
    have hfl := List.length_filter_le (fun y => decide (multiplyShift w₀ M₀ seed y =
      multiplyShift w₀ M₀ seed x)) (keys.take (u.regs bI))
    rw [List.length_take] at hfl; omega
  have hfit_cnt1 : Fits w (u.mem (workBase + multiplyShift w₀ M₀ seed x) + 1) :=
    hfit_in.of_le (by omega)
  have hrIn := (hregs bIn (by decide) (by decide) (by decide) (by decide)).trans hin
  refine WP.exists_execWithin ?_
  wram_exec [hrIn, hmem_x]
  refine WP.of_execWithin (mulShiftBuild_exec (M := M₀) hw₀ hw seed x
    (by wram_simp [hregs bOne (by decide) (by decide) (by decide) (by decide), h1])
    (by wram_simp [hregs bTwo (by decide) (by decide) (by decide) (by decide), h2])
    (by wram_simp [hregs bSeed (by decide) (by decide) (by decide) (by decide), hseed])
    (by wram_simp)
    (by wram_simp [hregs bMask (by decide) (by decide) (by decide) (by decide), hmask])
    (by wram_simp [hregs bShift (by decide) (by decide) (by decide) (by decide), hshift])).within ?_
  wram_exec [hregs bWork (by decide) (by decide) (by decide) (by decide), hwork,
    hregs bOne (by decide) (by decide) (by decide) (by decide), h1]
  refine ⟨by wram_simp,
    fun r h1' h2' h3' h4' => by wram_simp [h1', h2', h3', h4', hregs r h1' h2' h3' h4'],
    fun j hj => ?_, fun a ha => ?_⟩
  · wram_simp
    rw [take_succ_filter_eq keys _ hlt, List.length_append, ← hcnt j hj]
    by_cases hjeq : multiplyShift w₀ M₀ seed x = j
    · simp [x, hjeq]
    · have hne : workBase + j ≠ workBase + multiplyShift w₀ M₀ seed x := by omega
      simp [x, hjeq, Function.update_of_ne hne]
  · have hne : a ≠ workBase + multiplyShift w₀ M₀ seed x := by omega
    wram_simp [hne, hframe a ha]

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
      (∀ r, r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → y.regs r = d.regs r) ∧
      (∀ j < 2 ^ M₀, y.mem (workBase + j) =
        (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
      (∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → y.mem a = d.mem a) := by
  have hsetup : ∃ u₁,
      ExecWithin w (ram_exact[bKey ← bWork; bTmp ← bM0] : Code .exact rBuild) d u₁ 2 ∧
      u₁.regs bKey = workBase ∧ u₁.regs bTmp = 2 ^ M₀ ∧ u₁.mem = d.mem ∧
      (∀ r, r ≠ bKey → r ≠ bTmp → u₁.regs r = d.regs r) := by
    refine WP.exists_execWithin ?_; wram_exec [hwork, hm0]
    exact ⟨by wram_simp, by wram_simp, rfl, fun r h1' h2' => by wram_simp [h1', h2']⟩
  obtain ⟨u₁, hu₁, hu1k, hu1t, hu1m, hu1r⟩ := hsetup
  obtain ⟨u₂, hu₂, hu2r, hu2z, hu2f⟩ := zeroRangeCode_execWithin hfit_work hu1k hu1t
    ((hu1r bZero (by decide) (by decide)).trans h0) ((hu1r bOne (by decide) (by decide)).trans h1)
  have hu₃ : ExecWithin w (ram_exact[bI ← #0] : Code .exact rBuild) u₂ (u₂.set bI 0) 1 :=
    (Exec.const (fits_zero w)).within
  let I : Data rBuild → Prop := fun u =>
    u.regs bI ≤ keys.length ∧
    (∀ r, r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → u.regs r = d.regs r) ∧
    (∀ j < 2 ^ M₀, u.mem (workBase + j) =
      ((keys.take (u.regs bI)).filter
        (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
    (∀ a, a < workBase ∨ workBase + 2 ^ M₀ ≤ a → u.mem a = d.mem a)
  have hI0 : I (u₂.set bI 0) :=
    ⟨by simp, fun r h1' h2' h3' h4' => by
      simp only [Data.set_regs, Function.update_of_ne h1']
      exact (hu2r r h1' h2').trans (hu1r r h3' h4'),
      fun j hj => by simpa [Data.set_regs] using hu2z (workBase + j) (by omega) (by omega),
      fun a ha => by simpa [hu1m] using hu2f a ha⟩
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt bI bN)
    (body := (ram_exact[
      bAddr ← bIn + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
      bAddr ← bWork + bTmp; bTmp ← *bAddr; bTmp ← bTmp + bOne; *bAddr ← bTmp;
      bI ← bI + bOne] : Code .exact rBuild))
    I (fun u => keys.length - u.regs bI) (T := 12) (fun u ⟨_, hregs, hcnt, hframe⟩ hc => by
      have hlt : u.regs bI < keys.length := by
        have := (hregs bN (by decide) (by decide) (by decide) (by decide)).trans hn
        simpa [Cond.Holds, this] using hc
      obtain ⟨v, hv, hvi, hvr, hvc, hvf⟩ := countBucketsBody_step hw₀ hM₀ hw seed keys hfit_in
        hfit_work hdisj hkeys hin hwork h1 h2 hmask hshift hseed hlt hregs hcnt hframe
      exact ⟨v, hv, ⟨by omega, hvr, hvc, hvf⟩, by omega⟩) hI0
  obtain ⟨y, hy, ⟨hle, hregs, hcnt, hframe⟩, hnotc⟩ := hloop
  have hi_eq : y.regs bI = keys.length := by
    simp only [Cond.Holds, hregs bN (by decide) (by decide) (by decide) (by decide), hn] at hnotc
    omega
  refine ⟨y, (hu₁.seq (hu₂.seq (hu₃.seq hy))).mono (by simp [Data.set_regs]; omega),
    hregs, fun j hj => by simpa [hi_eq] using hcnt j hj, hframe⟩

/-- Check whether `∑_{j < m₀} counts[j]^2 ≤ 4 * n` without overflowing `w` bits on large buckets
(guarding `b_j² ≤ rem` via exact division `b_j ≤ rem / b_j`), setting `bOk = 1` iff the bound
holds. Runs in `≤ 12 * m₀ + 6` instructions and preserves all memory. -/
def checkSumSqCode : Code .exact rBuild :=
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

private theorem checkSumSqBody_step {w n m₀ workBase : ℕ}
    (hfit_4n : Fits w (4 * n)) (hfit_work : Fits w (workBase + m₀))
    (cnt : ℕ → ℕ) {d u : Data rBuild}
    (hcnt : ∀ j < m₀, d.mem (workBase + j) = cnt j)
    (hwork : d.regs bWork = workBase) (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1)
    (hlt : u.regs bJ < m₀) (humem : u.mem = d.mem)
    (hregs : ∀ r, r ≠ bTarget → r ≠ bOk → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp →
      u.regs r = d.regs r)
    (hst : (u.regs bOk = 1 ∧ (∑ k ∈ Finset.range (u.regs bJ), cnt k ^ 2) ≤ 4 * n ∧
        u.regs bTarget = 4 * n - ∑ k ∈ Finset.range (u.regs bJ), cnt k ^ 2) ∨
      (u.regs bOk = 0 ∧ 4 * n < ∑ k ∈ Finset.range (u.regs bJ), cnt k ^ 2)) :
    ∃ v, ExecWithin w
        (ram_exact[
          if bOk = bOne then [
            bAddr ← bWork + bJ; bKey ← *bAddr;
            if bZero < bKey then [
              bTmp ← bTarget / bKey;
              if bTmp < bKey then [ bOk ← #0 ]
              else [ bTmp ← bKey * bKey; bTarget ← bTarget - bTmp ]
            ] else [ bTmp ← bZero ]
          ] else [ bTmp ← bZero ];
          bJ ← bJ + bOne] : Code .exact rBuild) u v 10 ∧
      v.regs bJ = u.regs bJ + 1 ∧ v.mem = d.mem ∧
      (∀ r, r ≠ bTarget → r ≠ bOk → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp →
        v.regs r = d.regs r) ∧
      ((v.regs bOk = 1 ∧ (∑ k ∈ Finset.range (v.regs bJ), cnt k ^ 2) ≤ 4 * n ∧
          v.regs bTarget = 4 * n - ∑ k ∈ Finset.range (v.regs bJ), cnt k ^ 2) ∨
        (v.regs bOk = 0 ∧ 4 * n < ∑ k ∈ Finset.range (v.regs bJ), cnt k ^ 2)) := by
  have hworku := (hregs bWork (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hwork
  have hu0' :=
    (hregs bZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0
  have hu1' :=
    (hregs bOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
  have hmemj : u.mem (workBase + u.regs bJ) = cnt (u.regs bJ) := humem ▸ hcnt _ hlt
  have hSsucc : ∑ k ∈ Finset.range (u.regs bJ + 1), cnt k ^ 2 =
      (∑ k ∈ Finset.range (u.regs bJ), cnt k ^ 2) + cnt (u.regs bJ) * cnt (u.regs bJ) := by
    rw [Finset.sum_range_succ, sq]
  have hrem_le : u.regs bOk = 1 → u.regs bTarget ≤ 4 * n := fun h => by
    rcases hst with ⟨_, _, ht⟩ | ⟨h0', _⟩ <;> omega
  have hsq_le : u.regs bOk = 1 → 0 < cnt (u.regs bJ) →
      ¬(u.regs bTarget / cnt (u.regs bJ) < cnt (u.regs bJ)) →
      cnt (u.regs bJ) * cnt (u.regs bJ) ≤ u.regs bTarget := fun _ hpos hge =>
    (Nat.le_div_iff_mul_le hpos).mp (not_lt.mp hge)
  refine WP.exists_execWithin ?_
  wram_exec [hworku, hu0', hu1', hmemj]
  · rcases hst with ⟨_, hSle, ht⟩ | ⟨h0', _⟩
    · have hgt : u.regs bTarget < cnt (u.regs bJ) * cnt (u.regs bJ) :=
        lt_of_not_ge fun h => not_le.mpr ‹_› ((Nat.le_div_iff_mul_le ‹_›).mpr h)
      refine ⟨by wram_simp, humem, fun r h1' h2' h3' h4' h5' h6' => by
        wram_simp [h1', h2', h3', h4', h5', h6', hregs r h1' h2' h3' h4' h5' h6'],
        Or.inr ⟨by wram_simp, by wram_simp [hSsucc]; omega⟩⟩
    · omega
  · rcases hst with ⟨_, hSle, ht⟩ | ⟨h0', _⟩
    · have hle_sq := hsq_le ‹_› ‹_› ‹_›
      refine ⟨by wram_simp, humem, fun r h1' h2' h3' h4' h5' h6' => by
        wram_simp [h1', h2', h3', h4', h5', h6', hregs r h1' h2' h3' h4' h5' h6'],
        Or.inl ⟨by wram_simp [‹u.regs bOk = 1›], by wram_simp [hSsucc]; omega,
          by wram_simp [hSsucc]; omega⟩⟩
    · omega
  · have h0c : cnt (u.regs bJ) = 0 := by omega
    rcases hst with ⟨_, hSle, ht⟩ | ⟨h0', _⟩
    · refine ⟨by wram_simp, humem, fun r h1' h2' h3' h4' h5' h6' => by
        wram_simp [h1', h2', h3', h4', h5', h6', hregs r h1' h2' h3' h4' h5' h6'],
        Or.inl ⟨by wram_simp [‹u.regs bOk = 1›], by wram_simp [hSsucc, h0c]; omega,
          by wram_simp [hSsucc, h0c]; omega⟩⟩
    · omega
  · rcases hst with ⟨h1', _, _⟩ | ⟨h0', hSgt⟩
    · exact absurd h1' ‹_›
    · refine ⟨by wram_simp, humem, fun r h1' h2' h3' h4' h5' h6' => by
        wram_simp [h1', h2', h3', h4', h5', h6', hregs r h1' h2' h3' h4' h5' h6'],
        Or.inr ⟨by wram_simp [h0'], by wram_simp [hSsucc]; omega⟩⟩

/-- Exact execution of `checkSumSqCode`: `y.regs bOk = 1 ↔ ∑ j < m₀, cnt j ^ 2 ≤ 4 * n`, running
in `≤ 12 * m₀ + 6` instructions without `w`-bit overflow and preserving all memory. -/
theorem checkSumSqCode_execWithin {w n m₀ workBase : ℕ} (hw : 2 ≤ w)
    (hfit_4n : Fits w (4 * n)) (hfit_work : Fits w (workBase + m₀))
    (cnt : ℕ → ℕ) {d : Data rBuild}
    (hcnt : ∀ j < m₀, d.mem (workBase + j) = cnt j)
    (hn : d.regs bN = n) (hwork : d.regs bWork = workBase) (hm0 : d.regs bM0 = m₀)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) :
    ∃ y, ExecWithin w checkSumSqCode d y (12 * m₀ + 6) ∧
      y.mem = d.mem ∧
      (∀ r, r ≠ bTarget → r ≠ bOk → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp →
        y.regs r = d.regs r) ∧
      (y.regs bOk = 1 ↔ ∑ j ∈ Finset.range m₀, cnt j ^ 2 ≤ 4 * n) ∧
      (y.regs bOk = 0 ∨ y.regs bOk = 1) := by
  have hinit : ∃ u₀, ExecWithin w
      (ram_exact[bTarget ← bN + bN; bTarget ← bTarget + bTarget; bOk ← #1; bJ ← #0] :
        Code .exact rBuild) d u₀ 4 ∧
      u₀.regs bTarget = 4 * n ∧ u₀.regs bOk = 1 ∧ u₀.regs bJ = 0 ∧ u₀.mem = d.mem ∧
      (∀ r, r ≠ bTarget → r ≠ bOk → r ≠ bJ → u₀.regs r = d.regs r) := by
    refine WP.exists_execWithin ?_; wram_exec [hn]
    exact ⟨by wram_simp; omega, by wram_simp, by wram_simp, rfl,
      fun r h1' h2' h3' => by wram_simp [h1', h2', h3']⟩
  obtain ⟨u₀, hu₀, hu0t, hu0ok, hu0j, hu0m, hu0r⟩ := hinit
  let I : Data rBuild → Prop := fun u =>
    u.regs bJ ≤ m₀ ∧ u.mem = d.mem ∧
    (∀ r, r ≠ bTarget → r ≠ bOk → r ≠ bJ → r ≠ bAddr → r ≠ bKey → r ≠ bTmp →
      u.regs r = d.regs r) ∧
    ((u.regs bOk = 1 ∧ (∑ k ∈ Finset.range (u.regs bJ), cnt k ^ 2) ≤ 4 * n ∧
        u.regs bTarget = 4 * n - ∑ k ∈ Finset.range (u.regs bJ), cnt k ^ 2) ∨
      (u.regs bOk = 0 ∧ 4 * n < ∑ k ∈ Finset.range (u.regs bJ), cnt k ^ 2))
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt bJ bM0)
    (body := (ram_exact[
      if bOk = bOne then [
        bAddr ← bWork + bJ; bKey ← *bAddr;
        if bZero < bKey then [
          bTmp ← bTarget / bKey;
          if bTmp < bKey then [ bOk ← #0 ]
          else [ bTmp ← bKey * bKey; bTarget ← bTarget - bTmp ]
        ] else [ bTmp ← bZero ]
      ] else [ bTmp ← bZero ];
      bJ ← bJ + bOne] : Code .exact rBuild))
    I (fun u => m₀ - u.regs bJ) (T := 10) (fun u ⟨_, humem, hregs, hst⟩ hc => by
      have hm0u := (hregs bM0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hm0
      have hlt : u.regs bJ < m₀ := by simpa [Cond.Holds, hm0u] using hc
      obtain ⟨v, hv, hvj, hvm, hvr, hvst⟩ :=
        checkSumSqBody_step hfit_4n hfit_work cnt hcnt hwork h0 h1 hlt humem hregs hst
      exact ⟨v, hv, ⟨by omega, hvm, hvr, hvst⟩, by omega⟩)
    ⟨by omega, hu0m, fun r _ _ _ _ _ _ => hu0r r ‹_› ‹_› ‹_›,
      Or.inl ⟨hu0ok, by simp [hu0j], by simp [hu0j, hu0t]⟩⟩
  obtain ⟨y, hy, ⟨_, hymem, hyregs, hyst⟩, hnotc⟩ := hloop
  have hj_eq : y.regs bJ = m₀ := by
    have :=
      (hyregs bM0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm0
    have : ¬(y.regs bJ < m₀) := by simpa [Cond.Holds, this] using hnotc
    omega
  refine ⟨y, (hu₀.seq hy).mono (by simp [hu0j]; omega), hymem, hyregs, ?_, ?_⟩
  · rcases hyst with ⟨h1', hle', _⟩ | ⟨h0', hgt'⟩
    · rw [hj_eq] at hle'; simp [h1', hle']
    · rw [hj_eq] at hgt'; simp [h0', not_le.mpr hgt']
  · rcases hyst with ⟨h1', _, _⟩ | ⟨h0', _⟩
    · exact Or.inr h1'
    · exact Or.inl h0'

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
  obtain ⟨u, hu, huregs, hucnt, huframe⟩ :=
    countBucketsCode_execWithin hw₀ hM₀ hw seed keys hfit_in hfit_work hdisj hkeys
      hin hn hwork hm0 h0 h1 h2 hmask hshift hseed
  let cnt (j : ℕ) : ℕ :=
    (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length
  obtain ⟨y, hy, hymem, hyregs, hyok, hybit⟩ :=
    checkSumSqCode_execWithin (by omega) hfit_4n hfit_work cnt hucnt
      ((huregs bN (by decide) (by decide) (by decide) (by decide)).trans hn)
      ((huregs bWork (by decide) (by decide) (by decide) (by decide)).trans hwork)
      ((huregs bM0 (by decide) (by decide) (by decide) (by decide)).trans hm0)
      ((huregs bZero (by decide) (by decide) (by decide) (by decide)).trans h0)
      ((huregs bOne (by decide) (by decide) (by decide) (by decide)).trans h1)
  have hsum : ∑ j ∈ Finset.range (2 ^ M₀), cnt j ^ 2 =
      ∑ j ∈ Finset.range (2 ^ M₀),
        (keys.toFinset.filter fun x => multiplyShift w₀ M₀ seed x = j).card ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
    dsimp only [cnt]
    rw [nodup_length_filter_eq_card hnd]
    simp only [decide_eq_true_eq]
  refine ⟨y, (hu.seq hy).mono (by omega),
    fun r h1' h2' h3' h4' h5' h6' h7' =>
      (hyregs r h6' h7' h2' h3' h4' h5').trans (huregs r h1' h3' h4' h5'),
    fun j hj => hymem ▸ hucnt j hj, fun a ha => hymem ▸ huframe a ha,
    hsum ▸ hyok, hybit⟩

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

private theorem prefixSumsBody_step {w m₀ workBase n : ℕ}
    (hfit_work : Fits w (workBase + 3 * m₀)) (hfit_n : Fits w n)
    (cnt : ℕ → ℕ) (hsum_le : ∑ j ∈ Finset.range m₀, cnt j ≤ n)
    {d u : Data rBuild}
    (hcnt : ∀ j < m₀, d.mem (workBase + j) = cnt j)
    (hwork : d.regs bWork = workBase) (hm0 : d.regs bM0 = m₀) (h1 : d.regs bOne = 1)
    (hlt : u.regs bJ < m₀) (hst : u.regs bStart = ∑ k ∈ Finset.range (u.regs bJ), cnt k)
    (hregs : ∀ r, r ≠ bStart → r ≠ bJ → r ≠ bAddr → r ≠ bTmp → u.regs r = d.regs r)
    (hstarts : ∀ j < u.regs bJ, u.mem (workBase + m₀ + j) = ∑ k ∈ Finset.range j, cnt k)
    (hcurs : ∀ j < u.regs bJ, u.mem (workBase + 2 * m₀ + j) = ∑ k ∈ Finset.range j, cnt k)
    (hframe : ∀ a, a < workBase + m₀ ∨ workBase + 3 * m₀ ≤ a → u.mem a = d.mem a) :
    ∃ v, ExecWithin w
        (ram_exact[
          bAddr ← bWork + bM0; bAddr ← bAddr + bJ; *bAddr ← bStart;
          bAddr ← bAddr + bM0; *bAddr ← bStart;
          bAddr ← bWork + bJ; bTmp ← *bAddr; bStart ← bStart + bTmp; bJ ← bJ + bOne] :
          Code .exact rBuild) u v 9 ∧
      v.regs bJ = u.regs bJ + 1 ∧ v.regs bStart = ∑ k ∈ Finset.range (v.regs bJ), cnt k ∧
      (∀ r, r ≠ bStart → r ≠ bJ → r ≠ bAddr → r ≠ bTmp → v.regs r = d.regs r) ∧
      (∀ j < v.regs bJ, v.mem (workBase + m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
      (∀ j < v.regs bJ, v.mem (workBase + 2 * m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
      (∀ a, a < workBase + m₀ ∨ workBase + 3 * m₀ ≤ a → v.mem a = d.mem a) := by
  have hworku := (hregs bWork (by decide) (by decide) (by decide) (by decide)).trans hwork
  have hm0u := (hregs bM0 (by decide) (by decide) (by decide) (by decide)).trans hm0
  have h1u := (hregs bOne (by decide) (by decide) (by decide) (by decide)).trans h1
  have hmemj : u.mem (workBase + u.regs bJ) = cnt (u.regs bJ) :=
    (hframe _ (by omega)).trans (hcnt _ hlt)
  have hsum_succ : ∑ k ∈ Finset.range (u.regs bJ + 1), cnt k ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans hsum_le
  have hfit_s : Fits w (∑ k ∈ Finset.range (u.regs bJ), cnt k + cnt (u.regs bJ)) :=
    hfit_n.of_le (by rw [← Finset.sum_range_succ]; exact hsum_succ)
  refine WP.exists_execWithin ?_
  wram_exec [hworku, hm0u, h1u, hst,
    show workBase + m₀ + u.regs bJ + m₀ = workBase + 2 * m₀ + u.regs bJ by omega]
  refine ⟨by wram_simp,
    by wram_simp [Finset.sum_range_succ,
      show workBase + u.regs bJ ≠ workBase + 2 * m₀ + u.regs bJ by omega,
      show workBase + u.regs bJ ≠ workBase + m₀ + u.regs bJ by omega, hmemj],
    fun r h1' h2' h3' h4' => by wram_simp [h1', h2', h3', h4', hregs r h1' h2' h3' h4'],
    fun j hj => ?_, fun j hj => ?_, fun a ha => ?_⟩
  · wram_simp at hj
    have hne2 : workBase + m₀ + j ≠ workBase + 2 * m₀ + u.regs bJ := by omega
    by_cases hjeq : j = u.regs bJ
    · subst hjeq; wram_simp [hne2]
    · have hne1 : workBase + m₀ + j ≠ workBase + m₀ + u.regs bJ := by omega
      wram_simp [hne1, hne2, hstarts j (by omega)]
  · wram_simp at hj
    by_cases hjeq : j = u.regs bJ
    · subst hjeq; wram_simp
    · have hne2 : workBase + 2 * m₀ + j ≠ workBase + 2 * m₀ + u.regs bJ := by omega
      have hne1 : workBase + 2 * m₀ + j ≠ workBase + m₀ + u.regs bJ := by omega
      wram_simp [hne1, hne2, hcurs j (by omega)]
  · have hne1 : a ≠ workBase + m₀ + u.regs bJ := by omega
    have hne2 : a ≠ workBase + 2 * m₀ + u.regs bJ := by omega
    wram_simp [hne1, hne2, hframe a ha]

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
  have hinit : ∃ u₀, ExecWithin w (ram_exact[bStart ← #0; bJ ← #0] : Code .exact rBuild) d u₀ 2 ∧
      u₀.regs bStart = 0 ∧ u₀.regs bJ = 0 ∧ u₀.mem = d.mem ∧
      (∀ r, r ≠ bStart → r ≠ bJ → u₀.regs r = d.regs r) := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨by wram_simp, by wram_simp, rfl, fun r h1' h2' => by wram_simp [h1', h2']⟩
  obtain ⟨u₀, hu₀, hu0s, hu0j, hu0m, hu0r⟩ := hinit
  let I : Data rBuild → Prop := fun u =>
    u.regs bJ ≤ m₀ ∧ u.regs bStart = ∑ k ∈ Finset.range (u.regs bJ), cnt k ∧
    (∀ r, r ≠ bStart → r ≠ bJ → r ≠ bAddr → r ≠ bTmp → u.regs r = d.regs r) ∧
    (∀ j < u.regs bJ, u.mem (workBase + m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
    (∀ j < u.regs bJ, u.mem (workBase + 2 * m₀ + j) = ∑ k ∈ Finset.range j, cnt k) ∧
    (∀ a, a < workBase + m₀ ∨ workBase + 3 * m₀ ≤ a → u.mem a = d.mem a)
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt bJ bM0)
    (body := (ram_exact[
      bAddr ← bWork + bM0; bAddr ← bAddr + bJ; *bAddr ← bStart;
      bAddr ← bAddr + bM0; *bAddr ← bStart;
      bAddr ← bWork + bJ; bTmp ← *bAddr; bStart ← bStart + bTmp; bJ ← bJ + bOne] :
      Code .exact rBuild))
    I (fun u => m₀ - u.regs bJ) (T := 9) (fun u ⟨_, hst, hregs, hstarts, hcurs, hframe⟩ hc => by
      have hm0u := (hregs bM0 (by decide) (by decide) (by decide) (by decide)).trans hm0
      have hlt : u.regs bJ < m₀ := by simpa [Cond.Holds, hm0u] using hc
      obtain ⟨v, hv, hvj, hvs, hvr, hvst, hvc, hvf⟩ := prefixSumsBody_step hfit_work hfit_n cnt
        hsum_le hcnt hwork hm0 h1 hlt hst hregs hstarts hcurs hframe
      exact ⟨v, hv, ⟨by omega, hvs, hvr, hvst, hvc, hvf⟩, by omega⟩)
    ⟨by omega, by simp [hu0s, hu0j], fun r h1' h2' _ _ => hu0r r h1' h2',
      fun _ h => by omega, fun _ h => by omega, fun _ _ => hu0m ▸ rfl⟩
  obtain ⟨y, hy, ⟨hle, _, hregs, hstarts, hcurs, hframe⟩, hnotc⟩ := hloop
  have hj_eq : y.regs bJ = m₀ := by
    simp only [Cond.Holds, hregs bM0 (by decide) (by decide) (by decide) (by decide), hm0] at hnotc
    omega
  exact ⟨y, (hu₀.seq hy).mono (by simp [hu0j]; omega), hregs,
    fun j hj => hstarts j (hj_eq ▸ hj), fun j hj => hcurs j (hj_eq ▸ hj), hframe⟩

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
  have hjx : jx < 2 ^ M₀ := multiplyShift_lt_two_pow hM₀ seed x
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

private theorem scatterKeysBody_step {w w₀ M₀ inBase workBase : ℕ}
    (hw₀ : 0 < w₀) (hM₀ : M₀ ≤ w₀) (hw : 2 * w₀ ≤ w)
    (seed : Fin (2 ^ (w₀ - 1))) (keys : List (Fin (2 ^ w₀)))
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_work : Fits w (workBase + 3 * 2 ^ M₀ + keys.length))
    (hdisj : inBase + keys.length ≤ workBase + 2 * 2 ^ M₀ ∨
      workBase + 3 * 2 ^ M₀ + keys.length ≤ inBase)
    {d u : Data rBuild}
    (hkeys : ∀ i (hi : i < keys.length), d.mem (inBase + i) = keys[i].val)
    (hin : d.regs bIn = inBase) (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M₀)
    (hseed : d.regs bSeed = seed.val)
    (hlt : u.regs bI < keys.length)
    (hcb : u.regs bSecBits = workBase + 2 * 2 ^ M₀)
    (hsb : u.regs bWidth = workBase + 3 * 2 ^ M₀)
    (hregs : ∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp →
      r ≠ bStart → u.regs r = d.regs r)
    (hcurs : ∀ j < 2 ^ M₀, u.mem (workBase + 2 * 2 ^ M₀ + j) =
      (∑ t ∈ Finset.range j,
        (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = t))).length) +
        ((keys.take (u.regs bI)).filter
          (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length)
    (hscat : ∀ j < 2 ^ M₀, ∀ k (hk : k <
        ((keys.take (u.regs bI)).filter
          (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length),
      u.mem (workBase + 3 * 2 ^ M₀ +
        (∑ t ∈ Finset.range j,
          (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = t))).length) + k) =
        (((keys.take (u.regs bI)).filter
          (fun x => decide (multiplyShift w₀ M₀ seed x = j)))[k]'hk).val)
    (hframe : ∀ a, a < workBase + 2 * 2 ^ M₀ ∨ workBase + 3 * 2 ^ M₀ + keys.length ≤ a →
      u.mem a = d.mem a) :
    let starts (j : ℕ) := ∑ t ∈ Finset.range j,
      (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = t))).length
    ∃ v, ExecWithin w
        (ram_exact[
          bAddr ← bIn + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
          bAddr ← bSecBits + bTmp; bStart ← *bAddr; bTmp ← bStart + bOne; *bAddr ← bTmp;
          bAddr ← bWidth + bStart; *bAddr ← bKey; bI ← bI + bOne] : Code .exact rBuild) u v 14 ∧
      v.regs bI = u.regs bI + 1 ∧ v.regs bSecBits = workBase + 2 * 2 ^ M₀ ∧
      v.regs bWidth = workBase + 3 * 2 ^ M₀ ∧
      (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp →
        r ≠ bStart → v.regs r = d.regs r) ∧
      (∀ j < 2 ^ M₀, v.mem (workBase + 2 * 2 ^ M₀ + j) = starts j +
        ((keys.take (v.regs bI)).filter
          (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
      (∀ j < 2 ^ M₀, ∀ k (hk : k <
          ((keys.take (v.regs bI)).filter
            (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length),
        v.mem (workBase + 3 * 2 ^ M₀ + starts j + k) =
          (((keys.take (v.regs bI)).filter
            (fun x => decide (multiplyShift w₀ M₀ seed x = j)))[k]'hk).val) ∧
      (∀ a, a < workBase + 2 * 2 ^ M₀ ∨ workBase + 3 * 2 ^ M₀ + keys.length ≤ a →
        v.mem a = d.mem a) := by
  intro starts
  let cnt (j : ℕ) := (keys.filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length
  let pref (i j : ℕ) :=
    ((keys.take i).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length
  let x := keys[u.regs bI]'hlt
  have hjx : multiplyShift w₀ M₀ seed x < 2 ^ M₀ := multiplyShift_lt_two_pow hM₀ seed x
  have hmem_x : u.mem (inBase + u.regs bI) = x.val := (hframe _ (by omega)).trans (hkeys _ hlt)
  have hpos_lt :
      starts (multiplyShift w₀ M₀ seed x) + pref (u.regs bI) (multiplyShift w₀ M₀ seed x) <
      keys.length := by
    have hsum := sum_filter_length_range keys (multiplyShift w₀ M₀ seed) fun y _ =>
      multiplyShift_lt_two_pow hM₀ seed y
    have hbound : starts (multiplyShift w₀ M₀ seed x) + cnt (multiplyShift w₀ M₀ seed x) ≤
        keys.length := hsum ▸ (Finset.sum_range_succ cnt _).symm ▸
      Finset.sum_le_sum_of_subset (Finset.range_mono hjx)
    have hsucc : pref (u.regs bI + 1) (multiplyShift w₀ M₀ seed x) =
        pref (u.regs bI) (multiplyShift w₀ M₀ seed x) + 1 := by
      dsimp only [pref]; rw [take_succ_filter_eq keys _ hlt]; simp [x]
    have hle := (List.Sublist.filter (fun y => decide (multiplyShift w₀ M₀ seed y =
      multiplyShift w₀ M₀ seed x)) (List.take_sublist (u.regs bI + 1) keys)).length_le
    change pref (u.regs bI + 1) (multiplyShift w₀ M₀ seed x) ≤ cnt _ at hle; omega
  have hrIn : u.regs bIn = inBase := by rw [hregs] <;> first | exact hin | decide
  have hr1 : u.regs bOne = 1 := by rw [hregs] <;> first | exact h1 | decide
  have hr2 : u.regs bTwo = 2 := by rw [hregs] <;> first | exact h2 | decide
  have hrSeed : u.regs bSeed = seed.val := by rw [hregs] <;> first | exact hseed | decide
  have hrMask : u.regs bMask = 2 ^ w₀ - 1 := by rw [hregs] <;> first | exact hmask | decide
  have hrShift : u.regs bShift = w₀ - M₀ := by rw [hregs] <;> first | exact hshift | decide
  refine WP.exists_execWithin ?_
  wram_exec [hrIn, hmem_x]
  refine WP.of_execWithin (mulShiftBuild_exec (M := M₀) hw₀ hw seed x
    (by wram_simp [hr1]) (by wram_simp [hr2]) (by wram_simp [hrSeed]) (by wram_simp)
    (by wram_simp [hrMask]) (by wram_simp [hrShift])).within ?_
  wram_exec [hcb, hsb, hcurs _ hjx, hr1]
  refine ⟨by wram_simp, by wram_simp [hcb], by wram_simp [hsb],
    fun r h1' h2' h3' h4' h5' h6' h7' => by
      wram_simp [h1', h2', h3', h4', h5', h6', h7', hregs r h1' h2' h3' h4' h5' h6' h7'],
    fun j hj => ?_, fun j hj k hk => ?_, fun a ha => ?_⟩
  · have hne_sc : workBase + 2 * 2 ^ M₀ + j ≠ workBase + 3 * 2 ^ M₀ +
        (starts (multiplyShift w₀ M₀ seed x) + pref (u.regs bI) (multiplyShift w₀ M₀ seed x)) := by
      omega
    dsimp only [starts, pref] at hne_sc
    wram_simp [hne_sc]
    rw [take_succ_filter_eq keys _ hlt, List.length_append]
    by_cases hjeq : multiplyShift w₀ M₀ seed x = j
    · wram_simp [hjeq]; simp [x, hjeq, Nat.add_assoc, starts]
    · have hne_c : workBase + 2 * 2 ^ M₀ + j ≠
          workBase + 2 * 2 ^ M₀ + multiplyShift w₀ M₀ seed x := by omega
      wram_simp [hne_c, hcurs j hj]; simp [x, hjeq, starts]
  · wram_simp at hk ⊢
    exact scatterKeys_update_slots hM₀ seed keys hlt hscat j hj k hk
  · have hne1 : a ≠ workBase + 3 * 2 ^ M₀ +
        (starts (multiplyShift w₀ M₀ seed x) + pref (u.regs bI) (multiplyShift w₀ M₀ seed x)) := by
      omega
    dsimp only [starts, pref] at hne1
    have hne2 : a ≠ workBase + 2 * 2 ^ M₀ + multiplyShift w₀ M₀ seed x := by omega
    wram_simp [hne1, hne2, hframe a ha]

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
  have hinit : ∃ u₀, ExecWithin w
      (ram_exact[bSecBits ← bWork + bM0; bSecBits ← bSecBits + bM0;
        bWidth ← bSecBits + bM0; bI ← #0] : Code .exact rBuild) d u₀ 4 ∧
      u₀.regs bSecBits = workBase + 2 * 2 ^ M₀ ∧ u₀.regs bWidth = workBase + 3 * 2 ^ M₀ ∧
      u₀.regs bI = 0 ∧ u₀.mem = d.mem ∧
      (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bI → u₀.regs r = d.regs r) := by
    refine WP.exists_execWithin ?_; wram_exec [hwork, hm0]
    exact ⟨by wram_simp; omega, by wram_simp; omega, by wram_simp, rfl,
      fun r h1' h2' h3' => by wram_simp [h1', h2', h3']⟩
  obtain ⟨u₀, hu₀, hu0cb, hu0sb, hu0i, hu0m, hu0r⟩ := hinit
  let I : Data rBuild → Prop := fun u =>
    u.regs bI ≤ keys.length ∧ u.regs bSecBits = workBase + 2 * 2 ^ M₀ ∧
    u.regs bWidth = workBase + 3 * 2 ^ M₀ ∧
    (∀ r, r ≠ bSecBits → r ≠ bWidth → r ≠ bI → r ≠ bAddr → r ≠ bKey → r ≠ bTmp → r ≠ bStart →
      u.regs r = d.regs r) ∧
    (∀ j < 2 ^ M₀, u.mem (workBase + 2 * 2 ^ M₀ + j) = starts j +
      ((keys.take (u.regs bI)).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length) ∧
    (∀ j < 2 ^ M₀, ∀ k (hk : k <
        ((keys.take (u.regs bI)).filter (fun x => decide (multiplyShift w₀ M₀ seed x = j))).length),
      u.mem (workBase + 3 * 2 ^ M₀ + starts j + k) =
        (((keys.take (u.regs bI)).filter
          (fun x => decide (multiplyShift w₀ M₀ seed x = j)))[k]'hk).val) ∧
    (∀ a, a < workBase + 2 * 2 ^ M₀ ∨ workBase + 3 * 2 ^ M₀ + keys.length ≤ a → u.mem a = d.mem a)
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt bI bN)
    (body := (ram_exact[
      bAddr ← bIn + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
      bAddr ← bSecBits + bTmp; bStart ← *bAddr; bTmp ← bStart + bOne; *bAddr ← bTmp;
      bAddr ← bWidth + bStart; *bAddr ← bKey; bI ← bI + bOne] : Code .exact rBuild))
    I (fun u => keys.length - u.regs bI) (T := 14)
    (fun u ⟨_, hcb, hsb, hregs, hcurs, hscat, hframe⟩ hc => by
      have hnu := (hregs bN (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hn
      have hlt : u.regs bI < keys.length := by simpa [Cond.Holds, hnu] using hc
      obtain ⟨v, hv, hvi, hvcb, hvsb, hvr, hvc, hvs, hvf⟩ := scatterKeysBody_step hw₀ hM₀ hw seed
        keys hfit_in hfit_work hdisj hkeys hin h1 h2 hmask hshift hseed hlt hcb hsb hregs hcurs
        hscat hframe
      exact ⟨v, hv, ⟨by omega, hvcb, hvsb, hvr, hvc, hvs, hvf⟩, by omega⟩)
    ⟨by omega, hu0cb, hu0sb, fun r h1' h2' h3' _ _ _ _ => hu0r r h1' h2' h3',
      fun j hj => by simpa [hu0i, hu0m] using hcurs0 j hj,
      fun _ _ _ hk => by simp [hu0i] at hk, fun _ _ => hu0m ▸ rfl⟩
  obtain ⟨y, hy, ⟨_, _, _, hregs, _, hscat, hframe⟩, hnotc⟩ := hloop
  have hi_eq : y.regs bI = keys.length := by
    have := (hregs bN (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hn
    have : ¬(y.regs bI < keys.length) := by simpa [Cond.Holds, this] using hnotc
    omega
  exact ⟨y, (hu₀.seq hy).mono (by simp [hu0i]; omega), hregs,
    fun j hj k hk => by simpa [hi_eq] using hscat j hj k (by simpa [hi_eq] using hk), hframe⟩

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

private theorem secTryInsertBody_step {w w₀ M outBase relOff sliceBase : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w)
    (seed : Fin (2 ^ (w₀ - 1))) {L : List (Fin (2 ^ w₀))} (hnd : L.Nodup)
    (hfit_blk : Fits w (outBase + relOff + 2 ^ M)) (hfit_slice : Fits w (sliceBase + L.length))
    (hdisj : sliceBase + L.length ≤ outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ sliceBase)
    {d u : Data rBuild}
    (hslice : ∀ k (hk : k < L.length), d.mem (sliceBase + k) = L[k].val)
    (hbase : d.regs bBase = outBase) (hrel : d.regs bRelOff = relOff)
    (hstart : d.regs bStart = sliceBase)
    (h0 : d.regs bZero = 0) (h1 : d.regs bOne = 1) (h2 : d.regs bTwo = 2)
    (hmask : d.regs bMask = 2 ^ w₀ - 1) (hshift : d.regs bShift = w₀ - M)
    (hseed : d.regs bSeed = seed.val)
    (hlt : u.regs bI < L.length) (hbit : u.regs bOk = 0 ∨ u.regs bOk = 1)
    (hregs : ∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → u.regs r = d.regs r)
    (hok_iff : u.regs bOk = 1 ↔
      Set.InjOn (multiplyShift w₀ M seed) ((L.take (u.regs bI)).toFinset : Set (Fin (2 ^ w₀))))
    (hslots : u.regs bOk = 1 → ∀ s < 2 ^ M,
      (u.mem (outBase + relOff + s) = 0 ↔
        ∀ x ∈ L.take (u.regs bI), multiplyShift w₀ M seed x ≠ s) ∧
      (∀ x ∈ L.take (u.regs bI), multiplyShift w₀ M seed x = s →
        u.mem (outBase + relOff + s) = x.val + 1))
    (hframe : ∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → u.mem a = d.mem a) :
    ∃ v, ExecWithin w
        (ram_exact[
          bAddr ← bStart + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
          bAddr ← bBase + bRelOff; bAddr ← bAddr + bTmp; bTmp ← *bAddr;
          if bTmp = bZero then [ bTmp ← bKey + bOne; *bAddr ← bTmp ] else [ bOk ← #0 ];
          bI ← bI + bOne] : Code .exact rBuild) u v 14 ∧
      v.regs bI = u.regs bI + 1 ∧ (v.regs bOk = 0 ∨ v.regs bOk = 1) ∧
      (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → v.regs r = d.regs r) ∧
      (v.regs bOk = 1 ↔
        Set.InjOn (multiplyShift w₀ M seed) ((L.take (v.regs bI)).toFinset : Set (Fin (2 ^ w₀)))) ∧
      (v.regs bOk = 1 → ∀ s < 2 ^ M,
        (v.mem (outBase + relOff + s) = 0 ↔
          ∀ x ∈ L.take (v.regs bI), multiplyShift w₀ M seed x ≠ s) ∧
        (∀ x ∈ L.take (v.regs bI), multiplyShift w₀ M seed x = s →
          v.mem (outBase + relOff + s) = x.val + 1)) ∧
      (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → v.mem a = d.mem a) := by
  let x := L[u.regs bI]'hlt
  have hmem_x : u.mem (sliceBase + u.regs bI) = x.val := (hframe _ (by omega)).trans (hslice _ hlt)
  have hs_lt : multiplyShift w₀ M seed x < 2 ^ M := multiplyShift_lt_two_pow hM seed x
  have hx_lt : x.val < 2 ^ w₀ := x.isLt
  have h1' : u.regs bOne = 1 := by rw [hregs] <;> first | exact h1 | decide
  have hinj_succ := injOn_take_succ_iff (f := multiplyShift w₀ M seed) hnd hlt
  have hr : ∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → u.regs r = d.regs r := hregs
  refine WP.exists_execWithin ?_
  wram_exec [(hr bStart (by decide) (by decide) (by decide) (by decide) (by decide)).trans hstart,
    hmem_x]
  refine WP.of_execWithin (mulShiftBuild_exec (M := M) hw₀ hw seed x (by wram_simp [h1'])
    (by wram_simp [hr bTwo (by decide) (by decide) (by decide) (by decide) (by decide), h2])
    (by wram_simp [hr bSeed (by decide) (by decide) (by decide) (by decide) (by decide), hseed])
    (by wram_simp)
    (by wram_simp [hr bMask (by decide) (by decide) (by decide) (by decide) (by decide), hmask])
    (by wram_simp [hr bShift (by decide) (by decide) (by decide) (by decide) (by decide), hshift])
    ).within ?_
  wram_exec [(hr bBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans hbase,
    (hr bRelOff (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrel,
    (hr bZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0, h1']
  · refine ⟨by wram_simp, by wram_simp; exact hbit,
      fun r h1' h2' h3' h4' h5' => by
        wram_simp [h1', h2', h3', h4', h5', hregs r h1' h2' h3' h4' h5'],
      by wram_simp [hinj_succ, ← hok_iff]
         exact ⟨fun hok1 => ⟨hok1, (hslots hok1 (multiplyShift w₀ M seed x) hs_lt).1.mp ‹_›⟩,
           fun h => h.1⟩,
      fun hok1 s hs => by
        wram_simp at hok1 ⊢
        exact secTryInsert_update_slots seed hlt hs_lt ‹_› (hslots hok1) s hs,
      fun a ha => by
        have hne : a ≠ outBase + relOff + multiplyShift w₀ M seed x := by omega
        wram_simp [hne, hframe a ha]⟩
  · refine ⟨by wram_simp, Or.inl (by wram_simp),
      fun r h1' h2' h3' h4' h5' => by
        wram_simp [h1', h2', h3', h4', h5', hregs r h1' h2' h3' h4' h5'],
      by wram_simp [hinj_succ, ← hok_iff]
         exact ⟨False.elim, fun ⟨hok1, hno⟩ =>
           hc ((hslots hok1 (multiplyShift w₀ M seed x) hs_lt).1.mpr hno)⟩,
      fun h => by wram_simp at h, hframe⟩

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
  have hsetup : ∃ u₁, ExecWithin w
      (ram_exact[bKey ← bBase + bRelOff; bTmp ← bWidth] : Code .exact rBuild) d u₁ 2 ∧
      u₁.regs bKey = outBase + relOff ∧ u₁.regs bTmp = 2 ^ M ∧ u₁.mem = d.mem ∧
      (∀ r, r ≠ bKey → r ≠ bTmp → u₁.regs r = d.regs r) := by
    refine WP.exists_execWithin ?_; wram_exec [hbase, hrel, hwidth]
    exact ⟨by wram_simp, by wram_simp, rfl, fun r h1' h2' => by wram_simp [h1', h2']⟩
  obtain ⟨u₁, hu₁, hu1k, hu1t, hu1m, hu1r⟩ := hsetup
  obtain ⟨u₂, hu₂, hu2r, hu2z, hu2f⟩ := zeroRangeCode_execWithin hfit_blk hu1k hu1t
    ((hu1r bZero (by decide) (by decide)).trans h0) ((hu1r bOne (by decide) (by decide)).trans h1)
  have hinit2 : ∃ u₃, ExecWithin w (ram_exact[bOk ← #1; bI ← #0] : Code .exact rBuild) u₂ u₃ 2 ∧
      u₃.regs bOk = 1 ∧ u₃.regs bI = 0 ∧ u₃.mem = u₂.mem ∧
      (∀ r, r ≠ bOk → r ≠ bI → u₃.regs r = u₂.regs r) := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨by wram_simp, by wram_simp, rfl, fun r h1' h2' => by wram_simp [h1', h2']⟩
  obtain ⟨u₃, hu₃, hu3ok, hu3i, hu3m, hu3r⟩ := hinit2
  let I : Data rBuild → Prop := fun u =>
    u.regs bI ≤ L.length ∧ (u.regs bOk = 0 ∨ u.regs bOk = 1) ∧
    (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → u.regs r = d.regs r) ∧
    (u.regs bOk = 1 ↔
      Set.InjOn (multiplyShift w₀ M seed) ((L.take (u.regs bI)).toFinset : Set (Fin (2 ^ w₀)))) ∧
    (u.regs bOk = 1 → ∀ s < 2 ^ M,
      (u.mem (outBase + relOff + s) = 0 ↔
        ∀ x ∈ L.take (u.regs bI), multiplyShift w₀ M seed x ≠ s) ∧
      (∀ x ∈ L.take (u.regs bI), multiplyShift w₀ M seed x = s →
        u.mem (outBase + relOff + s) = x.val + 1)) ∧
    (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → u.mem a = d.mem a)
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt bI bTarget)
    (body := (ram_exact[
      bAddr ← bStart + bI; bKey ← *bAddr; ⟪mulShiftBuild⟫;
      bAddr ← bBase + bRelOff; bAddr ← bAddr + bTmp; bTmp ← *bAddr;
      if bTmp = bZero then [ bTmp ← bKey + bOne; *bAddr ← bTmp ] else [ bOk ← #0 ];
      bI ← bI + bOne] : Code .exact rBuild))
    I (fun u => L.length - u.regs bI) (T := 14)
    (fun u ⟨_, hbit, hregs, hok_iff, hslots, hframe⟩ hc => by
      have hlt : u.regs bI < L.length := by
        have :=
          (hregs bTarget (by decide) (by decide) (by decide) (by decide) (by decide)).trans htarg
        simpa [Cond.Holds, this] using hc
      obtain ⟨v, hv, hvi, hvb, hvr, hvok, hvsl, hvf⟩ := secTryInsertBody_step hw₀ hM hw seed hnd
        hfit_blk hfit_slice hdisj hslice hbase hrel hstart h0 h1 h2 hmask hshift hseed hlt hbit
        hregs hok_iff hslots hframe
      exact ⟨v, hv, ⟨by omega, hvb, hvr, hvok, hvsl, hvf⟩, by omega⟩)
    ⟨by omega, Or.inr hu3ok,
      fun r h1' h2' h3' h4' h5' =>
        ((hu3r r h5' h3').trans (hu2r r h3' h4')).trans (hu1r r h1' h2'),
      by simp [hu3ok, hu3i],
      fun _ s hs => by simp [hu3i, hu3m, hu2z (outBase + relOff + s) (by omega) (by omega)],
      fun a ha => by rw [hu3m, hu2f a ha, hu1m]⟩
  obtain ⟨y, hy, ⟨_, hbit, hregs, hok_iff, hslots, hframe⟩, hnotc⟩ := hloop
  have hi_eq : y.regs bI = L.length := by
    have := (hregs bTarget (by decide) (by decide) (by decide) (by decide) (by decide)).trans htarg
    have : ¬(y.regs bI < L.length) := by simpa [Cond.Holds, this] using hnotc
    omega
  exact ⟨y, (hu₁.seq (hu₂.seq (hu₃.seq hy))).mono (by simp [hu3i]; omega), hregs,
    by simpa [hi_eq] using hok_iff, hbit,
    fun h1' s hs => by simpa [hi_eq] using hslots h1' s hs, hframe⟩

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
