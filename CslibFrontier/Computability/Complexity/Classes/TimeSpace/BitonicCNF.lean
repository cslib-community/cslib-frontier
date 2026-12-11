/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Tableau.BitonicTrace
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Input-sorted Bitonic-trace constant-width 3-CNF encoding for `NTIME(n)`

Extends `Cslib.Circuits.Boolean.Tableau.BitonicTrace` with a second Bitonic sorting network over
the read-only input tape so that every `MultiTapeNTM` running in time `2 ^ m - 1` (with
`x.length + 2 ≤ 2 ^ m`) reduces to a 3-CNF formula `LinTable.formula tbl x : CNF ℕ` of
`O(2 ^ m * m ^ 3)` clauses where:

1. Every variable index lies in `[2 ^ B, 2 ^ (B + 1) - 1]`, so every variable has exact binary
   length `B + 1` under `encNat`.
2. Every clause has exactly 3 literals, so every framed clause under `encCNF` has exact constant
   bit-length `24 * B + 55`.
3. All clauses except `2 * x.length` trailing unit clauses depend only on `n = x.length`.

This constant-width structure serves as the combinatorial input to the follow-up streaming
reduction to `SAT` and virtual-input oracle (not proved in this module).

## Main definitions

* `Cslib.Complexity.TimeSpace.InputSortValid`: Bitonic-sort memory-check validity for the read-only
  input tape.
* `Cslib.Complexity.TimeSpace.LinTable`: finite transition lookup table for a fixed `MultiTapeNTM`.
* `Cslib.Complexity.TimeSpace.LinTable.varIdx`,
  `Cslib.Complexity.TimeSpace.LinTable.clauseBitWidth`: constant-width variable indexing and framed
  3-literal clause width.
* `Cslib.Complexity.TimeSpace.LinTable.tautCl`, `Cslib.Complexity.TimeSpace.LinTable.unitCl`,
  `Cslib.Complexity.TimeSpace.LinTable.binCl`, `Cslib.Complexity.TimeSpace.LinTable.triCl`,
  `Cslib.Complexity.TimeSpace.LinTable.xorCl`, `Cslib.Complexity.TimeSpace.LinTable.xnorCl`,
  `Cslib.Complexity.TimeSpace.LinTable.andCl`, `Cslib.Complexity.TimeSpace.LinTable.orCl`,
  `Cslib.Complexity.TimeSpace.LinTable.guardEqCl`, `Cslib.Complexity.TimeSpace.LinTable.eqCl`,
  `Cslib.Complexity.TimeSpace.LinTable.oneHotCl`: constant-width 3-CNF clause primitives.

## Main results

* `Cslib.Complexity.TimeSpace.inRead_iff_exists_inputSortValid`: Bitonic-sort equivalence for the
  input-read relation `∀ t, inSym t = inputSymAt x (inPos t).val`.
* `Cslib.Complexity.TimeSpace.LinTable.varIdx_inj`: injectivity of the shifted mixed-radix variable
  layout.
* `Cslib.Complexity.TimeSpace.LinTable.length_frame_encClause_eq`: exact constant framed bit-length
  `24 * B + 55` for every band-bounded 3-literal clause.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [L. Fortnow, *Time-space tradeoffs for satisfiability*][Fortnow2000]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-Space Lower Bounds for
  Satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Fact 3.1][Williams2014]
-/

public section

namespace Cslib.Complexity.TimeSpace

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity

/-! ### Part 1: Bitonic-sort memory verification for the read-only input tape -/

/-- Bitonic-sort validity predicate for verifying `∀ t, inSym t = inputSymAt x (inPos t).val`
using a `2 ^ (m + 1)`-wire sorting network. Wires `0 .. 2 ^ m - 1` hold initial input-tape write
records `(p + 1, 0, none, some x[p])` for `p < x.length` (and distinct dummy records at positions
`2 ^ (m + 1) + p` for `p ≥ x.length`); wires `2 ^ m .. 2 ^ (m + 1) - 1` hold read-only step
records `(inPos t, t + 1, inSym t, inSym t)`. -/
structure InputSortValid (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2))
    (inSym : Fin (2 ^ m) → Option Bool)
    (inLayer : Fin (numBitonicLayers (m + 1) + 1) → Fin (2 ^ (m + 1)) → TapeRec (m + 1)) :
    Prop where
  /-- Layer `0` wires `0 .. 2 ^ m - 1` hold initial input writes and dummy sentinel records. -/
  layer0_init : ∀ p : Fin (2 ^ m),
    inLayer 0 ⟨p.val, by rw [pow_succ]; omega⟩ =
      if hp : p.val < x.length then
        ⟨⟨p.val + 1, by rw [pow_succ, pow_succ]; omega⟩, ⟨0, Nat.two_pow_pos _⟩,
          none, some (x[p.val]'hp)⟩
      else
        ⟨⟨2 ^ (m + 1) + p.val, by rw [pow_succ, pow_succ]; omega⟩, ⟨0, Nat.two_pow_pos _⟩,
          none, none⟩
  /-- Layer `0` wires `2 ^ m .. 2 ^ (m + 1) - 1` hold per-step read-only input-tape accesses. -/
  layer0_read : ∀ t : Fin (2 ^ m),
    inLayer 0 ⟨2 ^ m + t.val, by rw [pow_succ]; omega⟩ =
      ⟨⟨(inPos t).val, by have := (inPos t).isLt; rw [pow_succ, pow_succ]; omega⟩,
       ⟨t.val + 1, by rw [pow_succ]; omega⟩,
       inSym t, inSym t⟩
  /-- Each sorting layer advances `inLayer` by one `xorBitonicLayer` step keyed by `tapeRecKey`. -/
  layer_step : ∀ ℓ : Fin (numBitonicLayers (m + 1)),
    let p :=
      (bitonicLayerParams (m + 1))[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams _).symm)
    inLayer ℓ.succ =
      xorBitonicLayer tapeRecKey (m + 1) (bitonicDir (m + 1) true p.1) (p.1 - p.2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
        (inLayer ℓ.castSucc)
  /-- The first record after sorting reads blank (`none`). -/
  sorted_first : (inLayer (Fin.last _) ⟨0, Nat.two_pow_pos _⟩).readSym = none
  /-- Each adjacent sorted record reads the previous written symbol at the same position, or
  `none` when moving to a new tape position. -/
  sorted_adj : ∀ (u : ℕ) (hu : u + 1 < 2 ^ (m + 1)),
    let prev := inLayer (Fin.last _) ⟨u, by omega⟩
    let curr := inLayer (Fin.last _) ⟨u + 1, hu⟩
    curr.readSym = if curr.pos = prev.pos then prev.writtenSym else none

/-- Initial layer `0` for the input-tape Bitonic sorting network. -/
private def initInLayer (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2))
    (inSym : Fin (2 ^ m) → Option Bool) : Fin (2 ^ (m + 1)) → TapeRec (m + 1) :=
  have h1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
  fun i =>
    if hi : i.val < 2 ^ m then
      if hp : i.val < x.length then
        ⟨⟨i.val + 1, by omega⟩, ⟨0, Nat.two_pow_pos _⟩, none, some (x[i.val]'hp)⟩
      else
        ⟨⟨2 ^ (m + 1) + i.val, by omega⟩, ⟨0, Nat.two_pow_pos _⟩, none, none⟩
    else
      let t : Fin (2 ^ m) := ⟨i.val - 2 ^ m, by have := i.isLt; omega⟩
      ⟨⟨(inPos t).val, by have := (inPos t).isLt; omega⟩,
       ⟨t.val + 1, by omega⟩, inSym t, inSym t⟩

private theorem initInLayer_key_inj (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2))
    (inSym : Fin (2 ^ m) → Option Bool) :
    Function.Injective (tapeRecKey ∘ initInLayer x hx inPos inSym) := by
  intro a b hab
  dsimp only [Function.comp_apply, tapeRecKey] at hab
  have hmod := congrArg (· % 2 ^ (m + 1)) hab
  have hdiv := congrArg (· / 2 ^ (m + 1)) hab
  have hpos : (initInLayer x hx inPos inSym a).pos.val =
      (initInLayer x hx inPos inSym b).pos.val := by
    rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (initInLayer x hx inPos inSym a).time.isLt, add_zero,
      mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (initInLayer x hx inPos inSym b).time.isLt, add_zero] at hdiv
    exact hdiv
  have htime : (initInLayer x hx inPos inSym a).time.val =
      (initInLayer x hx inPos inSym b).time.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (initInLayer x hx inPos inSym a).time.isLt,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (initInLayer x hx inPos inSym b).time.isLt]
      at hmod
    exact hmod
  by_cases ha : a.val < 2 ^ m <;> by_cases hb : b.val < 2 ^ m
  · dsimp only [initInLayer] at hpos
    simp only [ha, hb, ↓reduceDIte] at hpos
    by_cases hap : a.val < x.length <;> by_cases hbp : b.val < x.length
    · simp only [hap, hbp, ↓reduceDIte] at hpos
      exact Fin.ext (by omega)
    · simp only [hap, hbp, ↓reduceDIte] at hpos
      have : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
      omega
    · simp only [hap, hbp, ↓reduceDIte] at hpos
      have : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
      omega
    · simp only [hap, hbp, ↓reduceDIte] at hpos
      exact Fin.ext (by omega)
  · dsimp only [initInLayer] at htime
    simp only [ha, hb, ↓reduceDIte] at htime
    split_ifs at htime
  · dsimp only [initInLayer] at htime
    simp only [ha, hb, ↓reduceDIte] at htime
    split_ifs at htime
  · dsimp only [initInLayer] at htime
    simp only [ha, hb, ↓reduceDIte] at htime
    exact Fin.ext (by omega)

/-- **Input-tape Bitonic-sort equivalence:** all `2 ^ m` input reads agree with `inputSymAt x`
if and only if there exists a valid `2 ^ (m + 1)`-wire Bitonic sorting trace `inLayer`. -/
theorem inRead_iff_exists_inputSortValid (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool) :
    (∀ t : Fin (2 ^ m), inSym t = inputSymAt x (inPos t).val) ↔
      ∃ inLayer, InputSortValid x hx inPos inSym inLayer := by
  have h2m1_pos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
  have hsorted_of : ∀ (arr : Fin (2 ^ (m + 1)) → TapeRec (m + 1)),
      arr = initInLayer x hx inPos inSym →
      let out := xorBitonicSort tapeRecKey (m + 1) true arr
      (∀ u, ∃ i, out u = arr i) ∧ (∀ i, ∃ u, out u = arr i) ∧
        StrictMono (tapeRecKey ∘ out) := by
    intro arr harr out
    have hperm : (List.ofFn out).Perm (List.ofFn arr) :=
      xorBitonicSort_perm tapeRecKey (m + 1) true arr
    have hmono : Monotone (tapeRecKey ∘ out) := monotone_xorBitonicSort tapeRecKey (m + 1) arr
    have hsurj1 : ∀ u, ∃ i, out u = arr i := fun u => by
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 (hperm.subset (List.mem_ofFn.2 ⟨u, rfl⟩))
      exact ⟨i, hi.symm⟩
    have hsurj2 : ∀ i, ∃ u, out u = arr i := fun i =>
      List.mem_ofFn.1 (hperm.symm.subset (List.mem_ofFn.2 ⟨i, rfl⟩))
    have hinj_key0 : Function.Injective (tapeRecKey ∘ arr) :=
      harr ▸ initInLayer_key_inj x hx inPos inSym
    have hnodup0 : (List.ofFn arr).Nodup := List.nodup_ofFn.2 fun a b hab =>
      hinj_key0 (congrArg tapeRecKey hab)
    have hinj_out : Function.Injective out := List.nodup_ofFn.1 (hperm.nodup_iff.2 hnodup0)
    have hkey_inj : Function.Injective (tapeRecKey ∘ out) := by
      intro u v huv
      obtain ⟨iu, hiu⟩ := hsurj1 u
      obtain ⟨iv, hiv⟩ := hsurj1 v
      have heq_i : iu = iv := hinj_key0 (by
        simpa only [Function.comp_apply, hiu, hiv] using huv)
      exact hinj_out (hiu.trans ((congrArg arr heq_i).trans hiv.symm))
    exact ⟨hsurj1, hsurj2, hmono.strictMono_of_injective hkey_inj⟩
  let arr := initInLayer x hx inPos inSym
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  obtain ⟨hsurj1, hsurj2, hstrict⟩ := hsorted_of arr rfl
  have hnot_in_zero : ∀ i : Fin (2 ^ (m + 1)), ¬ i.val < 2 ^ m →
      xorBitonicSort tapeRecKey (m + 1) true arr ⟨0, h2m1_pos⟩ = arr i →
      ¬ (0 < (arr i).pos.val ∧ (arr i).pos.val < x.length + 1) := by
    rintro i hil hi ⟨h0, hlt⟩
    let p : Fin (2 ^ (m + 1)) := ⟨(arr i).pos.val - 1, by omega⟩
    obtain ⟨u', hu'⟩ := hsurj2 p
    have hkey_lt : tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr u') <
        tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr ⟨0, h2m1_pos⟩) := by
      rw [hu', hi]
      have hp1 : p.val < 2 ^ m := by dsimp only [p]; omega
      have hp2 : p.val < x.length := by dsimp only [p]; omega
      have hpeq : p.val + 1 = (arr i).pos.val := by dsimp only [p]; omega
      have harr_pos : (arr i).pos.val =
          (inPos ⟨i.val - 2 ^ m, by have := i.isLt; omega⟩).val := by
        dsimp only [arr, initInLayer]; simp only [hil, ↓reduceDIte]
      dsimp only [arr, initInLayer, tapeRecKey]
      simp only [hp1, hp2, hil, ↓reduceDIte]
      rw [hpeq, harr_pos]; omega
    exact Nat.not_lt_zero u'.val (hstrict.lt_iff_lt.1 hkey_lt)
  have hnot_in_adj : ∀ (u : ℕ) (hu : u + 1 < 2 ^ (m + 1)) (i2 : Fin (2 ^ (m + 1))),
      ¬ i2.val < 2 ^ m → xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩ = arr i2 →
      (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).pos ≠
        (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, by omega⟩).pos →
      ¬ (0 < (arr i2).pos.val ∧ (arr i2).pos.val < x.length + 1) := by
    rintro u hu i2 hi2_lt hi2 hsame ⟨h0, hlt⟩
    let p : Fin (2 ^ (m + 1)) := ⟨(arr i2).pos.val - 1, by omega⟩
    obtain ⟨u', hu'⟩ := hsurj2 p
    have hp1 : p.val < 2 ^ m := by dsimp only [p]; omega
    have hp2 : p.val < x.length := by dsimp only [p]; omega
    have hp_eq : p.val + 1 = (arr i2).pos.val := by dsimp only [p]; omega
    have harr_pos : (arr i2).pos.val =
        (inPos ⟨i2.val - 2 ^ m, by have := i2.isLt; omega⟩).val := by
      dsimp only [arr, initInLayer]; simp only [hi2_lt, ↓reduceDIte]
    have hkey_p_lt : tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr u') <
        tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩) := by
      rw [hu', hi2]
      dsimp only [arr, initInLayer, tapeRecKey]
      simp only [hp1, hp2, hi2_lt, ↓reduceDIte]
      rw [hp_eq, harr_pos]; omega
    have hu'_le : u' ≤ ⟨u, by omega⟩ :=
      Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 (hstrict.lt_iff_lt.1 hkey_p_lt))
    have hle1 : tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr u') ≤
        tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, by omega⟩) :=
      hstrict.monotone hu'_le
    have hlt12 : tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, by omega⟩) <
        tapeRecKey (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩) :=
      hstrict (Nat.lt_succ_self u)
    have hp_pos : (xorBitonicSort tapeRecKey (m + 1) true arr u').pos.val =
        (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).pos.val := by
      have hlhs : (xorBitonicSort tapeRecKey (m + 1) true arr u').pos.val = p.val + 1 := by
        rw [hu']; dsimp only [arr, initInLayer]; simp only [hp1, hp2, ↓reduceDIte]
      rw [hlhs, hp_eq, hi2]
    dsimp only [tapeRecKey] at hle1 hlt12
    rw [hp_pos] at hle1
    have h1 : (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).pos.val ≤
        (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, by omega⟩).pos.val := by
      have := (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, by omega⟩).time.isLt; nlinarith
    have h2 : (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, by omega⟩).pos.val ≤
        (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).pos.val := by
      have := (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).time.isLt; nlinarith
    exact hsame (Fin.ext (by omega))
  constructor
  · intro hread
    let inLayer : Fin (numBitonicLayers (m + 1) + 1) → Fin (2 ^ (m + 1)) → TapeRec (m + 1) :=
      fun ℓ =>
        applyBitonicLayers tapeRecKey (m + 1) true ((bitonicLayerParams (m + 1)).take ℓ.val) arr
    have hlast : inLayer (Fin.last _) = xorBitonicSort tapeRecKey (m + 1) true arr := by
      dsimp only [inLayer, xorBitonicSort]
      rw [Fin.val_last, ← length_bitonicLayerParams, List.take_length]
    refine ⟨inLayer, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      change arr ⟨p.val, _⟩ = _
      dsimp only [arr, initInLayer]
      simp only [p.isLt, ↓reduceDIte]
    · intro t
      change arr ⟨2 ^ m + t.val, _⟩ = _
      dsimp only [arr, initInLayer]
      simp only [show ¬(2 ^ m + t.val < 2 ^ m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    · intro ℓ
      exact applyBitonicLayers_take_succ tapeRecKey (m + 1) true arr ℓ _
    · rw [hlast]
      obtain ⟨i, hi⟩ := hsurj1 ⟨0, h2m1_pos⟩
      rw [hi]
      by_cases hil : i.val < 2 ^ m
      · dsimp only [arr, initInLayer]; simp only [hil, ↓reduceDIte]; split_ifs <;> rfl
      · have hnot := hnot_in_zero i hil hi
        dsimp only [arr, initInLayer] at hnot ⊢; simp only [hil, ↓reduceDIte] at hnot ⊢
        rw [hread ⟨i.val - 2 ^ m, by have := i.isLt; omega⟩]
        dsimp only [inputSymAt]; split_ifs <;> first | rfl | omega
    · intro u hu
      rw [hlast]
      obtain ⟨i1, hi1⟩ := hsurj1 ⟨u, by omega⟩
      obtain ⟨i2, hi2⟩ := hsurj1 ⟨u + 1, hu⟩
      have hkey12 : tapeRecKey (arr i1) < tapeRecKey (arr i2) := by
        rw [← hi1, ← hi2]; exact hstrict (Nat.lt_succ_self u)
      dsimp only
      rw [hi1, hi2]
      by_cases hi2_lt : i2.val < 2 ^ m
      · have hpos_ne : (arr i2).pos ≠ (arr i1).pos := by
          intro heq
          have ht2 : (arr i2).time.val = 0 := by
            dsimp only [arr, initInLayer]; simp only [hi2_lt, ↓reduceDIte]; split_ifs <;> rfl
          dsimp only [tapeRecKey] at hkey12
          rw [heq, ht2] at hkey12; omega
        rw [ite_eq_right hpos_ne]
        dsimp only [arr, initInLayer]; simp only [hi2_lt, ↓reduceDIte]; split_ifs <;> rfl
      · set t2 : Fin (2 ^ m) := ⟨i2.val - 2 ^ m, by have := i2.isLt; omega⟩
        have hcurr_rd : (arr i2).readSym = inputSymAt x (inPos t2).val := by
          dsimp only [arr, initInLayer]; simp only [hi2_lt, ↓reduceDIte]; exact hread t2
        have hcurr_pos : (arr i2).pos.val = (inPos t2).val := by
          dsimp only [arr, initInLayer]; simp only [hi2_lt, ↓reduceDIte]; rfl
        rw [hcurr_rd]
        by_cases hsame : (arr i2).pos = (arr i1).pos
        · rw [ite_eq_left hsame]
          have hpos1 : (arr i1).pos.val = (inPos t2).val :=
            (congrArg Fin.val hsame).symm.trans hcurr_pos
          by_cases hi1_lt : i1.val < 2 ^ m
          · dsimp only [arr, initInLayer] at hpos1 ⊢
            simp only [hi1_lt, ↓reduceDIte] at hpos1 ⊢
            by_cases hp1 : i1.val < x.length
            · simp only [hp1, ↓reduceDIte] at hpos1 ⊢
              dsimp only [inputSymAt]
              rw [← hpos1]
              simp only [Nat.succ_ne_zero, ↓reduceDIte, show i1.val + 1 < x.length + 1 by omega,
                Nat.add_sub_cancel]
            · simp only [hp1, ↓reduceDIte] at hpos1
              have := (inPos t2).isLt; omega
          · dsimp only [arr, initInLayer] at hpos1 ⊢
            simp only [hi1_lt, ↓reduceDIte] at hpos1 ⊢
            rw [hread ⟨i1.val - 2 ^ m, by have := i1.isLt; omega⟩, hpos1]
        · rw [ite_eq_right hsame]
          have hnot := hnot_in_adj u hu i2 hi2_lt hi2 (by rwa [hi1, hi2])
          rw [hcurr_pos] at hnot
          dsimp only [inputSymAt]; split_ifs <;> first | rfl | omega
  · rintro ⟨inLayer, hv⟩
    have hlayer0 : inLayer 0 = arr := by
      funext i
      by_cases hi : i.val < 2 ^ m
      · have h := hv.layer0_init ⟨i.val, hi⟩
        dsimp only [arr, initInLayer]; simp only [hi, ↓reduceDIte]; exact h
      · have ht : i.val - 2 ^ m < 2 ^ m := by have := i.isLt; omega
        have h := hv.layer0_read ⟨i.val - 2 ^ m, ht⟩
        have heq : (⟨2 ^ m + (i.val - 2 ^ m), by omega⟩ : Fin (2 ^ (m + 1))) = i :=
          Fin.ext (by dsimp only; omega)
        rw [heq] at h
        dsimp only [arr, initInLayer]; simp only [hi, ↓reduceDIte]; exact h
    have hlast : inLayer (Fin.last _) = xorBitonicSort tapeRecKey (m + 1) true arr := by
      have hrec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ numBitonicLayers (m + 1)),
          inLayer ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ =
            applyBitonicLayers tapeRecKey (m + 1) true
              ((bitonicLayerParams (m + 1)).take ℓ) arr := by
        intro ℓ
        induction ℓ with
        | zero => intro _; exact hlayer0
        | succ ℓ ih =>
          intro hℓ
          change inLayer (⟨ℓ, hℓ⟩ : Fin _).succ = _
          rw [hv.layer_step ⟨ℓ, hℓ⟩,
            applyBitonicLayers_take_succ tapeRecKey (m + 1) true arr ⟨ℓ, hℓ⟩]
          exact congrArg _ (ih (Nat.le_of_succ_le hℓ))
      have hfin : Fin.last (numBitonicLayers (m + 1)) =
          ⟨numBitonicLayers (m + 1), Nat.lt_succ_self _⟩ := rfl
      rw [hfin, hrec _ le_rfl, xorBitonicSort,
        List.take_of_length_le (length_bitonicLayerParams _).le]
    have hinit_case : ∀ i : Fin (2 ^ (m + 1)), i.val < 2 ^ m →
        ((arr i).time.val ≠ 0 → (arr i).readSym = inputSymAt x (arr i).pos.val ∧
          (arr i).writtenSym = (arr i).readSym) ∧
        ((arr i).pos.val < x.length + 2 → (arr i).writtenSym = inputSymAt x (arr i).pos.val) := by
      intro i hil
      dsimp only [arr, initInLayer]; simp only [hil, ↓reduceDIte]
      by_cases hp : i.val < x.length
      · simp only [hp, ↓reduceDIte]
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        dsimp only [inputSymAt]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, show i.val + 1 < x.length + 1 by omega,
          Nat.add_sub_cancel]
      · simp only [hp, ↓reduceDIte]
        exact ⟨fun h => absurd rfl h, fun hlt => by omega⟩
    have hsorted_val : ∀ (u : ℕ) (hu : u < 2 ^ (m + 1)),
        let r := xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, hu⟩
        (r.time.val ≠ 0 → r.readSym = inputSymAt x r.pos.val ∧ r.writtenSym = r.readSym) ∧
        (r.pos.val < x.length + 2 → r.writtenSym = inputSymAt x r.pos.val) := by
      intro u
      induction u with
      | zero =>
        intro hu
        have hrf : (xorBitonicSort tapeRecKey (m + 1) true arr ⟨0, hu⟩).readSym = none := by
          rw [← hlast]; exact hv.sorted_first
        obtain ⟨i, hi⟩ := hsurj1 ⟨0, hu⟩
        dsimp only
        by_cases hil : i.val < 2 ^ m
        · rw [hi]; exact hinit_case i hil
        · have hnot_in := hnot_in_zero i hil hi
          rw [hi] at hrf ⊢
          have hsym_none : inputSymAt x (arr i).pos.val = none := by
            dsimp only [inputSymAt]; split_ifs <;> first | rfl | omega
          have hw_eq_r : (arr i).writtenSym = (arr i).readSym := by
            dsimp only [arr, initInLayer]; simp only [hil, ↓reduceDIte]
          rw [hsym_none, hrf]
          exact ⟨fun _ => ⟨rfl, hw_eq_r.trans hrf⟩, fun _ => hw_eq_r.trans hrf⟩
      | succ u ih =>
        intro hu
        obtain ⟨_, ih_w⟩ := ih (by omega)
        have hadj := hv.sorted_adj u hu
        rw [hlast] at hadj
        dsimp only at hadj ⊢
        obtain ⟨i2, hi2⟩ := hsurj1 ⟨u + 1, hu⟩
        by_cases hi2_lt : i2.val < 2 ^ m
        · rw [hi2]; exact hinit_case i2 hi2_lt
        · have hw_eq_r : (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).writtenSym =
              (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).readSym := by
            rw [hi2]; dsimp only [arr, initInLayer]; simp only [hi2_lt, ↓reduceDIte]
          have hpos_lt :
              (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).pos.val < x.length + 2 := by
            rw [hi2]; dsimp only [arr, initInLayer]; simp only [hi2_lt, ↓reduceDIte]
            exact (inPos ⟨i2.val - 2 ^ m, by have := i2.isLt; omega⟩).isLt
          have hrd_eq : (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).readSym =
              inputSymAt x (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).pos.val := by
            rw [hadj]
            by_cases hsame : (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u + 1, hu⟩).pos =
                (xorBitonicSort tapeRecKey (m + 1) true arr ⟨u, by omega⟩).pos
            · rw [ite_eq_left hsame, hsame]
              exact ih_w (hsame ▸ hpos_lt)
            · rw [ite_eq_right hsame]
              have hnot_in := hnot_in_adj u hu i2 hi2_lt hi2 hsame
              rw [← hi2] at hnot_in
              dsimp only [inputSymAt]; split_ifs <;> first | rfl | omega
          exact ⟨fun _ => ⟨hrd_eq, hw_eq_r⟩, fun _ => hw_eq_r.trans hrd_eq⟩
    intro t
    let idx : Fin (2 ^ (m + 1)) := ⟨2 ^ m + t.val, by rw [pow_succ]; omega⟩
    obtain ⟨u, hu⟩ := hsurj2 idx
    obtain ⟨h1, _⟩ := hsorted_val u.val u.isLt
    rw [hu] at h1
    have hidx : arr idx =
        ⟨⟨(inPos t).val, by have := (inPos t).isLt; rw [pow_succ, pow_succ]; omega⟩,
         ⟨t.val + 1, by rw [pow_succ]; omega⟩, inSym t, inSym t⟩ := by
      dsimp only [arr, initInLayer, idx]
      simp only [show ¬(2 ^ m + t.val < 2 ^ m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hidx] at h1
    exact (h1 (Nat.succ_ne_zero t.val)).1

/-! ### Part 2: Finite NTM lookup table and constant-width 3-CNF primitives -/

/-- Pure finite Boolean-table summary of a fixed `MultiTapeNTM` and linear time parameters
`c₁ * n + c₂`. -/
structure LinTable where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Number of valid transitions (`≥ 1` because the halted self-loop is valid). -/
  numTr : ℕ
  /-- Proof that `numTr ≥ 1`. -/
  hnumTr : 1 ≤ numTr
  /-- `initOk[a]` iff transition `a` starts in `some q₀`. -/
  initOk : List Bool
  /-- `acceptOk[a]` iff transition `a` is halted (`curState = none`). -/
  acceptOk : List Bool
  /-- `stepStateOk[a * numTr + b]` iff `tr_b.curState = tr_a.action.state`. -/
  stepStateOk : List Bool
  /-- `outStepOk[(v * numTr + a) * 3 + v']` iff `v' = outViewStep v tr_a.action.output`. -/
  outStepOk : List Bool
  /-- `inDirOk[a * 3 + d]` iff input-head move of `a` has code `d ∈ {0: -1, 1: 0, 2: +1}`. -/
  inDirOk : List Bool
  /-- `wkDirOk[(j * numTr + a) * 3 + d]` iff work-tape `j` move of `a` has code `d`. -/
  wkDirOk : List Bool
  /-- Low bit of the 2-bit `(present, value)` encoding of `tr_a.workSyms j` at `j * numTr + a`. -/
  wkRead0 : List Bool
  /-- High bit of the 2-bit `(present, value)` encoding of `tr_a.workSyms j` at `j * numTr + a`. -/
  wkRead1 : List Bool
  /-- Low bit of the 2-bit `(present, value)` encoding of `tr_a.writtenSym j` at `j * numTr + a`. -/
  wkWrite0 : List Bool
  /-- High bit of the 2-bit encoding of `tr_a.writtenSym j` at `j * numTr + a`. -/
  wkWrite1 : List Bool
  /-- Multiplicative linear-time constant `c₁`. -/
  c₁ : ℕ
  /-- Additive linear-time constant `c₂`. -/
  c₂ : ℕ
  /-- Low bit of the 2-bit `(present, value)` encoding of `tr_a.inSym` at index `a`. -/
  inRead0 : List Bool
  /-- High bit of the 2-bit `(present, value)` encoding of `tr_a.inSym` at index `a`. -/
  inRead1 : List Bool

namespace LinTable

variable (tbl : LinTable)

/-- Step exponent `m(n) = max 2 (Nat.size (c₁ * n + c₂ + n + 3))` so `2 ^ m(n) = Θ(n)`,
`n + 2 ≤ 2 ^ m(n)`, and `c₁ * n + c₂ ≤ 2 ^ m(n) - 1`. -/
@[expose] def m (n : ℕ) : ℕ := max 2 (tbl.c₁ * n + tbl.c₂ + n + 3).size

theorem two_le_m (n : ℕ) : 2 ≤ tbl.m n := le_max_left _ _

theorem one_le_m (n : ℕ) : 1 ≤ tbl.m n := by have := tbl.two_le_m n; omega

theorem n_add_two_le_two_pow_m (n : ℕ) : n + 2 ≤ 2 ^ tbl.m n := by
  have h1 : tbl.c₁ * n + tbl.c₂ + n + 3 < 2 ^ (tbl.c₁ * n + tbl.c₂ + n + 3).size :=
    Nat.lt_size_self _
  have h2 : 2 ^ (tbl.c₁ * n + tbl.c₂ + n + 3).size ≤ 2 ^ tbl.m n :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  omega

theorem time_le_two_pow_m_sub_one (n : ℕ) : tbl.c₁ * n + tbl.c₂ ≤ 2 ^ tbl.m n - 1 := by
  have h1 : tbl.c₁ * n + tbl.c₂ + n + 3 < 2 ^ (tbl.c₁ * n + tbl.c₂ + n + 3).size :=
    Nat.lt_size_self _
  have h2 : 2 ^ (tbl.c₁ * n + tbl.c₂ + n + 3).size ≤ 2 ^ tbl.m n :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  omega

theorem two_pow_m_le (n : ℕ) : 2 ^ tbl.m n ≤ 2 * (tbl.c₁ + tbl.c₂ + 4) * (n + 2) := by
  dsimp only [m]
  rcases le_total 2 (tbl.c₁ * n + tbl.c₂ + n + 3).size with h | h
  · rw [max_eq_right h]
    set v := tbl.c₁ * n + tbl.c₂ + n + 3
    have hsz : 2 ^ v.size ≤ 2 * v := by
      have hv_pos : 0 < v := by dsimp only [v]; omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_one.mpr (Nat.size_pos.mpr hv_pos)
      have hlt : 2 ^ r ≤ v := Nat.lt_size.mp (by omega)
      rw [hr, pow_succ]
      omega
    dsimp only [v] at hsz
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem m_le_log2 (n : ℕ) :
    tbl.m n ≤ Nat.log2 (n + 2) + (tbl.c₁ + tbl.c₂ + 4).size + 3 := by
  dsimp only [m]
  have hbound : tbl.c₁ * n + tbl.c₂ + n + 3 ≤ (tbl.c₁ + tbl.c₂ + 4) * (n + 2) := by nlinarith
  have h1 : (tbl.c₁ * n + tbl.c₂ + n + 3).size ≤ ((tbl.c₁ + tbl.c₂ + 4) * (n + 2)).size :=
    Nat.size_le_size hbound
  have h2 : (tbl.c₁ + tbl.c₂ + 4) * (n + 2) <
      2 ^ ((tbl.c₁ + tbl.c₂ + 4).size + (Nat.log2 (n + 2) + 1)) := by
    rw [pow_add]
    have ha := Nat.lt_size_self (tbl.c₁ + tbl.c₂ + 4)
    have hb : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by omega) _
    exact Nat.mul_lt_mul'' ha hb
  have h3 := Nat.size_le.2 h2
  omega

/-- Mixed-radix variable stride dimensions at input length `n`. -/
@[expose] def rSub (n : ℕ) : ℕ := 6 * tbl.m n + tbl.numTr + 24
/-- Mixed-radix layer-coordinate stride at input length `n`. -/
@[expose] def rLay (n : ℕ) : ℕ := (tbl.m n + 3) * (tbl.m n + 3)
/-- Number of tape tracks (`k` work tapes plus the read-only input tape). -/
@[expose] def rTape : ℕ := tbl.k + 1
/-- Number of variable-block tags (`0..15`) in the mixed-radix layout. -/
@[expose] def rBlk : ℕ := 16

/-- Raw mixed-radix variable index before power-of-2 constant-width shifting. -/
@[expose] def rawVar (n wire blk tape layer sub : ℕ) : ℕ :=
  (((wire * rBlk + blk) * tbl.rTape + tape) * tbl.rLay n + layer) * tbl.rSub n + sub

/-- Strict upper bound on all in-range `rawVar` indices. -/
@[expose] def maxRawVar (n : ℕ) : ℕ :=
  2 ^ (tbl.m n + 1) * rBlk * tbl.rTape * tbl.rLay n * tbl.rSub n

/-- Constant bit-width exponent `B(n) = (maxRawVar n).size` so every shifted variable lies in
`[2 ^ B(n), 2 ^ (B(n) + 1) - 1]`. -/
@[expose] def varBitWidth (n : ℕ) : ℕ := (tbl.maxRawVar n).size

/-- Shifted variable index `2 ^ B(n) + rawVar ...`, having constant binary length `B(n) + 1`. -/
@[expose] def varIdx (n wire blk tape layer sub : ℕ) : ℕ :=
  2 ^ tbl.varBitWidth n + tbl.rawVar n wire blk tape layer sub

/-- Constant-width padding variable `2 ^ B(n)` (unused as any in-range coordinate if needed,
used only in tautologies `[(v0, true), (v0, false), (v0, false)]`). -/
@[expose] def padVar (n : ℕ) : ℕ := 2 ^ tbl.varBitWidth n

theorem rawVar_lt_maxRawVar (n : ℕ) {wire blk tape layer sub : ℕ}
    (hw : wire < 2 ^ (tbl.m n + 1)) (hb : blk < rBlk) (ht : tape < tbl.rTape)
    (hl : layer < tbl.rLay n) (hs : sub < tbl.rSub n) :
    tbl.rawVar n wire blk tape layer sub < tbl.maxRawVar n := by
  dsimp only [rawVar, maxRawVar]
  have h1 : wire * rBlk + blk < 2 ^ (tbl.m n + 1) * rBlk := by
    have : (wire + 1) * rBlk ≤ 2 ^ (tbl.m n + 1) * rBlk := Nat.mul_le_mul_right _ hw
    nlinarith
  have h2 : (wire * rBlk + blk) * tbl.rTape + tape <
      2 ^ (tbl.m n + 1) * rBlk * tbl.rTape := by
    have : (wire * rBlk + blk + 1) * tbl.rTape ≤
        2 ^ (tbl.m n + 1) * rBlk * tbl.rTape := Nat.mul_le_mul_right _ h1
    nlinarith
  have h3 : ((wire * rBlk + blk) * tbl.rTape + tape) * tbl.rLay n + layer <
      2 ^ (tbl.m n + 1) * rBlk * tbl.rTape * tbl.rLay n := by
    have : ((wire * rBlk + blk) * tbl.rTape + tape + 1) * tbl.rLay n ≤
        2 ^ (tbl.m n + 1) * rBlk * tbl.rTape * tbl.rLay n := Nat.mul_le_mul_right _ h2
    nlinarith
  have h4 : (((wire * rBlk + blk) * tbl.rTape + tape) * tbl.rLay n + layer + 1) * tbl.rSub n ≤
      2 ^ (tbl.m n + 1) * rBlk * tbl.rTape * tbl.rLay n * tbl.rSub n :=
    Nat.mul_le_mul_right _ h3
  nlinarith

private lemma mul_add_inj {a₁ a₂ b₁ b₂ d : ℕ} (h₁ : b₁ < d) (h₂ : b₂ < d)
    (heq : a₁ * d + b₁ = a₂ * d + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    have := congrArg (· % d) heq
    rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₁,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₂] at this
  exact ⟨by nlinarith, hb⟩

theorem varIdx_inj (n : ℕ) {w₁ w₂ b₁ b₂ t₁ t₂ l₁ l₂ s₁ s₂ : ℕ}
    (hb₁ : b₁ < rBlk) (hb₂ : b₂ < rBlk)
    (ht₁ : t₁ < tbl.rTape) (ht₂ : t₂ < tbl.rTape)
    (hl₁ : l₁ < tbl.rLay n) (hl₂ : l₂ < tbl.rLay n)
    (hs₁ : s₁ < tbl.rSub n) (hs₂ : s₂ < tbl.rSub n)
    (heq : tbl.varIdx n w₁ b₁ t₁ l₁ s₁ = tbl.varIdx n w₂ b₂ t₂ l₂ s₂) :
    w₁ = w₂ ∧ b₁ = b₂ ∧ t₁ = t₂ ∧ l₁ = l₂ ∧ s₁ = s₂ := by
  have hr : tbl.rawVar n w₁ b₁ t₁ l₁ s₁ = tbl.rawVar n w₂ b₂ t₂ l₂ s₂ := by
    dsimp only [varIdx] at heq; omega
  dsimp only [rawVar] at hr
  obtain ⟨hr1, hs_eq⟩ := mul_add_inj hs₁ hs₂ hr
  obtain ⟨hr2, hl_eq⟩ := mul_add_inj hl₁ hl₂ hr1
  obtain ⟨hr3, ht_eq⟩ := mul_add_inj ht₁ ht₂ hr2
  obtain ⟨hw_eq, hb_eq⟩ := mul_add_inj hb₁ hb₂ hr3
  exact ⟨hw_eq, hb_eq, ht_eq, hl_eq, hs_eq⟩

/-- Every natural in `[2 ^ B, 2 ^ (B + 1) - 1]` has exact `encNat` bit length `B + 1`. -/
theorem length_encNat_eq_of_band {B v : ℕ} (hlo : 2 ^ B ≤ v) (hhi : v < 2 ^ (B + 1)) :
    (encNat v).length = B + 1 := by
  have hlen : (encNat v).length = v.size := by
    simpa only [encNat_apply] using Nat.size_eq_bits_len v
  rw [hlen]
  apply le_antisymm
  · exact Nat.size_le.2 hhi
  · by_contra hlt
    push Not at hlt
    have hv := Nat.lt_size_self v
    have hpow : 2 ^ v.size ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Exact framed bit-length of any 3-literal clause whose variables all lie in `[2^B, 2^(B+1))`. -/
@[expose] def clauseBitWidth (B : ℕ) : ℕ := 24 * B + 55

theorem length_frame_encClause_eq {B : ℕ} {l₀ l₁ l₂ : Literal ℕ}
    (h0 : 2 ^ B ≤ l₀.1 ∧ l₀.1 < 2 ^ (B + 1))
    (h1 : 2 ^ B ≤ l₁.1 ∧ l₁.1 < 2 ^ (B + 1))
    (h2 : 2 ^ B ≤ l₂.1 ∧ l₂.1 < 2 ^ (B + 1)) :
    (delimit (encList (encProd encNat encBool) [l₀, l₁, l₂])).length = clauseBitWidth B := by
  have e0 := length_encNat_eq_of_band h0.1 h0.2
  have e1 := length_encNat_eq_of_band h1.1 h1.2
  have e2 := length_encNat_eq_of_band h2.1 h2.2
  simp only [length_delimit, encList_cons, encList_nil, List.append_nil, List.length_append,
    length_encProd, encBool_apply, List.length_singleton, e0, e1, e2, clauseBitWidth]
  omega

/-- Constant-width 3-literal clause constructors (padding 1- and 2-literal clauses to 3). -/
@[expose] def tautCl (n : ℕ) : Clause ℕ :=
  [(tbl.padVar n, true), (tbl.padVar n, false), (tbl.padVar n, false)]

/-- Constant-width 3-literal unit clause `[l, l, l]`. -/
@[expose] def unitCl (l : Literal ℕ) : Clause ℕ := [l, l, l]
/-- Constant-width 3-literal binary clause `[l₀, l₁, l₁]`. -/
@[expose] def binCl (l₀ l₁ : Literal ℕ) : Clause ℕ := [l₀, l₁, l₁]
/-- Constant-width 3-literal ternary clause `[l₀, l₁, l₂]`. -/
@[expose] def triCl (l₀ l₁ l₂ : Literal ℕ) : Clause ℕ := [l₀, l₁, l₂]

/-- Clause `off < 4` of the 3-CNF gadget enforcing `s = (a ^^ b)`. -/
@[expose] def xorCl (n : ℕ) (a b s : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then triCl (a, false) (b, false) (s, false)
  else if off == 1 then triCl (a, true) (b, true) (s, false)
  else if off == 2 then triCl (a, false) (b, true) (s, true)
  else if off == 3 then triCl (a, true) (b, false) (s, true)
  else tbl.tautCl n

/-- Clause `off < 4` of the 3-CNF gadget enforcing `e = (a == b)`. -/
@[expose] def xnorCl (n : ℕ) (a b e : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then triCl (a, false) (b, false) (e, true)
  else if off == 1 then triCl (a, true) (b, true) (e, true)
  else if off == 2 then triCl (a, false) (b, true) (e, false)
  else if off == 3 then triCl (a, true) (b, false) (e, false)
  else tbl.tautCl n

/-- Clause `off < 3` of the 3-CNF gadget enforcing `o = (a && b)`. -/
@[expose] def andCl (n : ℕ) (a b o : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then binCl (o, false) (a, true)
  else if off == 1 then binCl (o, false) (b, true)
  else if off == 2 then triCl (a, false) (b, false) (o, true)
  else tbl.tautCl n

/-- Clause `off < 3` of the 3-CNF gadget enforcing `o = (a || b)`. -/
@[expose] def orCl (n : ℕ) (a b o : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then binCl (a, false) (o, true)
  else if off == 1 then binCl (b, false) (o, true)
  else if off == 2 then triCl (o, false) (a, true) (b, true)
  else tbl.tautCl n

/-- Clause `off < 2` of the 3-CNF gadget enforcing `g.eval = false → (a = b)`. -/
@[expose] def guardEqCl (n : ℕ) (g : Literal ℕ) (a b : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then triCl g (a, false) (b, true)
  else if off == 1 then triCl g (a, true) (b, false)
  else tbl.tautCl n

/-- Clause `off < 2` of the 3-CNF gadget enforcing `a = b`. -/
@[expose] def eqCl (n : ℕ) (a b : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then binCl (a, false) (b, true)
  else if off == 1 then binCl (a, true) (b, false)
  else tbl.tautCl n

/-- Prefix-OR 1-hot clause gadget for `len` slots at `idx < len`, `csel < 5`. -/
@[expose] def oneHotCl (n wire blkHot blkOr len idx csel : ℕ) : Clause ℕ :=
  if idx < len then
    if idx == 0 then
      if csel == 0 then binCl (tbl.varIdx n wire blkOr 0 0 0, true)
          (tbl.varIdx n wire blkHot 0 0 0, false)
      else if csel == 1 then binCl (tbl.varIdx n wire blkOr 0 0 0, false)
          (tbl.varIdx n wire blkHot 0 0 0, true)
      else if csel == 4 && (idx + 1 == len) then unitCl (tbl.varIdx n wire blkOr 0 0 0, true)
      else tbl.tautCl n
    else
      if csel == 0 then binCl (tbl.varIdx n wire blkOr 0 0 idx, true)
          (tbl.varIdx n wire blkOr 0 0 (idx - 1), false)
      else if csel == 1 then binCl (tbl.varIdx n wire blkOr 0 0 idx, true)
          (tbl.varIdx n wire blkHot 0 0 idx, false)
      else if csel == 2 then
        triCl (tbl.varIdx n wire blkOr 0 0 idx, false)
          (tbl.varIdx n wire blkOr 0 0 (idx - 1), true)
          (tbl.varIdx n wire blkHot 0 0 idx, true)
      else if csel == 3 then binCl (tbl.varIdx n wire blkOr 0 0 (idx - 1), false)
          (tbl.varIdx n wire blkHot 0 0 idx, false)
      else if csel == 4 && (idx + 1 == len) then unitCl (tbl.varIdx n wire blkOr 0 0 idx, true)
      else tbl.tautCl n
  else tbl.tautCl n

theorem tautCl_eval (n : ℕ) (σ : ℕ → Bool) : (tbl.tautCl n).eval σ = true := by
  simp only [tautCl, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false]
  cases σ (tbl.padVar n) <;> rfl

private lemma forall_lt_two {P : ℕ → Prop} : (∀ k < 2, P k) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩,
   fun ⟨h0, h1⟩ k hk => by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption⟩

private lemma forall_lt_three {P : ℕ → Prop} : (∀ k < 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩, fun ⟨h0, h1, h2⟩ k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> assumption⟩

private lemma forall_lt_four {P : ℕ → Prop} : (∀ k < 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩,
   fun ⟨h0, h1, h2, h3⟩ k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> assumption⟩

theorem unitCl_eval_iff (σ : ℕ → Bool) (l : Literal ℕ) :
    (unitCl l).eval σ = true ↔ σ l.1 = l.2 := by
  rcases l with ⟨v, b⟩
  simp only [unitCl, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases σ v <;> cases b <;> decide

theorem binCl_eval_iff (σ : ℕ → Bool) (l₀ l₁ : Literal ℕ) :
    (binCl l₀ l₁).eval σ = true ↔ σ l₀.1 = l₀.2 ∨ σ l₁.1 = l₁.2 := by
  rcases l₀ with ⟨v₀, b₀⟩; rcases l₁ with ⟨v₁, b₁⟩
  simp only [binCl, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases σ v₀ <;> cases b₀ <;> cases σ v₁ <;> cases b₁ <;> decide

theorem triCl_eval_iff (σ : ℕ → Bool) (l₀ l₁ l₂ : Literal ℕ) :
    (triCl l₀ l₁ l₂).eval σ = true ↔ σ l₀.1 = l₀.2 ∨ σ l₁.1 = l₁.2 ∨ σ l₂.1 = l₂.2 := by
  simp only [triCl, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨_, h, hx⟩ => h.elim (· ▸ Or.inl hx) (·.elim (· ▸ Or.inr (Or.inl hx))
    (· ▸ Or.inr (Or.inr hx))),
    fun h => h.elim (⟨l₀, .inl rfl, ·⟩) (·.elim (⟨l₁, .inr (.inl rfl), ·⟩)
      (⟨l₂, .inr (.inr rfl), ·⟩))⟩

theorem xorCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b s : ℕ) :
    (∀ off < 4, (tbl.xorCl n a b s off).eval σ = true) ↔ σ s = (σ a ^^ σ b) := by
  simp only [forall_lt_four, xorCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ s <;> decide

theorem xnorCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b e : ℕ) :
    (∀ off < 4, (tbl.xnorCl n a b e off).eval σ = true) ↔ σ e = (σ a == σ b) := by
  simp only [forall_lt_four, xnorCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ e <;> decide

theorem andCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.andCl n a b o off).eval σ = true) ↔ σ o = (σ a && σ b) := by
  simp only [forall_lt_three, andCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff,
    triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ o <;> decide

theorem orCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.orCl n a b o off).eval σ = true) ↔ σ o = (σ a || σ b) := by
  simp only [forall_lt_three, orCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff,
    triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ o <;> decide

theorem guardEqCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (g : Literal ℕ) (a b : ℕ) :
    (∀ off < 2, (tbl.guardEqCl n g a b off).eval σ = true) ↔ (σ g.1 = !g.2 → σ a = σ b) := by
  rcases g with ⟨gv, gb⟩
  simp only [forall_lt_two, guardEqCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    triCl_eval_iff]
  cases gb <;> cases σ gv <;> cases σ a <;> cases σ b <;> decide

theorem eqCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b : ℕ) :
    (∀ off < 2, (tbl.eqCl n a b off).eval σ = true) ↔ σ a = σ b := by
  simp only [forall_lt_two, eqCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff]
  cases σ a <;> cases σ b <;> decide

end LinTable

end Cslib.Complexity.TimeSpace
