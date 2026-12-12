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
import CslibFrontier.Foundations.Data.Nat.Div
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
reduction to `SAT` and virtual-input oracle (not proved in this module). Unlike
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear` (which compiles an
input-sweeping NTM with machine-specialized clause generators and relies on post-hoc variable
shifting in `CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability`), the
encoding here compiles directly from `Tableau.BitonicTrace`, natively band-shifts every variable
into `[2 ^ B, 2 ^ (B + 1))`, and supports `encLinTable`-uniform fixed-degree clause generation in
`BitonicFormulaPolyTime`.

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
* `Cslib.Complexity.TimeSpace.LinTable.oneHotCl_eval_iff`: prefix-OR 1-hot equivalence for
  `oneHotCl`.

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

private theorem initInLayer_lt (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool)
    {i : Fin (2 ^ (m + 1))} (hi : i.val < 2 ^ m) :
    initInLayer x hx inPos inSym i =
      if hp : i.val < x.length then
        ⟨⟨i.val + 1, by have := pow_succ 2 m; have := pow_succ 2 (m + 1); omega⟩,
          ⟨0, Nat.two_pow_pos _⟩, none, some (x[i.val]'hp)⟩
      else
        ⟨⟨2 ^ (m + 1) + i.val, by have := pow_succ 2 m; have := pow_succ 2 (m + 1); omega⟩,
          ⟨0, Nat.two_pow_pos _⟩, none, none⟩ := by
  dsimp only [initInLayer]
  simp only [hi, ↓reduceDIte]

private theorem initInLayer_ge (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool)
    {i : Fin (2 ^ (m + 1))} (hi : ¬ i.val < 2 ^ m) :
    let t : Fin (2 ^ m) := ⟨i.val - 2 ^ m, by have := i.isLt; have := pow_succ 2 m; omega⟩
    initInLayer x hx inPos inSym i =
      ⟨⟨(inPos t).val, by
          have := (inPos t).isLt; have := pow_succ 2 m; have := pow_succ 2 (m + 1); omega⟩,
       ⟨t.val + 1, by have := pow_succ 2 m; omega⟩, inSym t, inSym t⟩ := by
  dsimp only [initInLayer]
  simp only [hi, ↓reduceDIte]

private theorem pos_le_of_tapeRecKey_le {L : ℕ} {r₁ r₂ : TapeRec L}
    (h : tapeRecKey r₁ ≤ tapeRecKey r₂) : r₁.pos.val ≤ r₂.pos.val := by
  dsimp only [tapeRecKey] at h
  have := r₂.time.isLt
  nlinarith

private theorem initInLayer_key_inj (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool) :
    Function.Injective (tapeRecKey ∘ initInLayer x hx inPos inSym) := by
  intro a b hab
  have hpos := le_antisymm (pos_le_of_tapeRecKey_le hab.le) (pos_le_of_tapeRecKey_le hab.symm.le)
  have htime : (initInLayer x hx inPos inSym a).time.val =
      (initInLayer x hx inPos inSym b).time.val :=
    Nat.add_left_cancel ((congrArg (· * 2 ^ (m + 1) + _) hpos.symm).trans hab)
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  dsimp only [initInLayer] at hpos htime
  split_ifs at hpos htime <;> dsimp only at hpos htime <;> exact Fin.ext (by omega)

/-- Any layer sequence advancing by `xorBitonicLayer` along `bitonicLayerParams d` ends at
`xorBitonicSort`. -/
private theorem eq_xorBitonicSort_of_layer_step {α κ : Type*} [LinearOrder κ]
    (key : α → κ) {d : ℕ} (layers : Fin (numBitonicLayers d + 1) → Fin (2 ^ d) → α)
    (hstep : ∀ ℓ : Fin (numBitonicLayers d),
      let p := (bitonicLayerParams d)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams d).symm)
      layers ℓ.succ =
        xorBitonicLayer key d (bitonicDir d true p.1) (p.1 - p.2)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
          (layers ℓ.castSucc)) :
    layers (Fin.last _) = xorBitonicSort key d true (layers 0) := by
  have hrec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ numBitonicLayers d),
      layers ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ =
        applyBitonicLayers key d true ((bitonicLayerParams d).take ℓ) (layers 0) := fun ℓ => by
    induction ℓ with
    | zero => exact fun _ => rfl
    | succ ℓ ih =>
      intro hℓ
      change layers (⟨ℓ, hℓ⟩ : Fin _).succ = _
      rw [hstep ⟨ℓ, hℓ⟩, applyBitonicLayers_take_succ key d true (layers 0) ⟨ℓ, hℓ⟩]
      exact congrArg _ (ih (Nat.le_of_succ_le hℓ))
  exact (hrec _ le_rfl).trans (congrArg (fun l => applyBitonicLayers key d true l (layers 0))
    (List.take_of_length_le (length_bitonicLayerParams d).le))

/-- Key-injective `xorBitonicSort` yields a bijection on indices and strictly increasing keys. -/
private theorem xorBitonicSort_strictMono_of_key_inj {α κ : Type*} [LinearOrder κ]
    (key : α → κ) {d : ℕ} (arr : Fin (2 ^ d) → α) (hinj : Function.Injective (key ∘ arr)) :
    let out := xorBitonicSort key d true arr
    (∀ u, ∃ i, out u = arr i) ∧ (∀ i, ∃ u, out u = arr i) ∧ StrictMono (key ∘ out) := by
  intro out
  have hperm := xorBitonicSort_perm key d true arr
  have h1 : ∀ u, ∃ i, out u = arr i := fun u =>
    (List.mem_ofFn.1 (hperm.subset (List.mem_ofFn.2 ⟨u, rfl⟩))).imp fun _ h => h.symm
  have hinj_out : Function.Injective out := List.nodup_ofFn.1 (hperm.nodup_iff.2
    (List.nodup_ofFn.2 fun _ _ h => hinj (congrArg key h)))
  refine ⟨h1, fun i => List.mem_ofFn.1 (hperm.symm.subset (List.mem_ofFn.2 ⟨i, rfl⟩)),
    (monotone_xorBitonicSort key d arr).strictMono_of_injective fun u v h => ?_⟩
  obtain ⟨iu, hiu⟩ := h1 u
  obtain ⟨iv, hiv⟩ := h1 v
  exact hinj_out (hiu.trans ((congrArg arr (hinj
    (by simpa only [Function.comp_apply, ← hiu, ← hiv] using h))).trans hiv.symm))

/-- Structural properties of initial/dummy (`i < 2 ^ m`) vs. read (`2 ^ m ≤ i`) records in
`initInLayer`. -/
private theorem initInLayer_spec (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool)
    (i : Fin (2 ^ (m + 1))) :
    let r := initInLayer x hx inPos inSym i
    (r.time.val = 0 → r.readSym = none ∧
      (r.pos.val < x.length + 2 → r.writtenSym = inputSymAt x r.pos.val)) ∧
    (r.time.val ≠ 0 → r.pos.val < x.length + 2 ∧ r.writtenSym = r.readSym ∧
      ∃ t : Fin (2 ^ m), r.pos.val = (inPos t).val ∧ r.readSym = inSym t) := by
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  by_cases hi : i.val < 2 ^ m
  · rw [initInLayer_lt x hx inPos inSym hi]
    split_ifs with hp
    · refine ⟨fun _ => ⟨rfl, fun _ => ?_⟩, fun h => absurd rfl h⟩
      dsimp only [inputSymAt]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, show i.val + 1 < x.length + 1 by omega,
        Nat.add_sub_cancel]
    · exact ⟨fun _ => ⟨rfl, fun hlt => by dsimp only at hlt; omega⟩, fun h => absurd rfl h⟩
  · rw [initInLayer_ge x hx inPos inSym hi]
    exact ⟨fun h => absurd h (Nat.succ_ne_zero _),
      fun _ => ⟨(inPos _).isLt, rfl, _, rfl, rfl⟩⟩

/-- **Input-tape Bitonic-sort equivalence:** all `2 ^ m` input reads agree with `inputSymAt x`
if and only if there exists a valid `2 ^ (m + 1)`-wire Bitonic sorting trace `inLayer`. -/
theorem inRead_iff_exists_inputSortValid (x : List Bool) {m : ℕ} (hx : x.length + 2 ≤ 2 ^ m)
    (inPos : Fin (2 ^ m) → Fin (x.length + 2)) (inSym : Fin (2 ^ m) → Option Bool) :
    (∀ t : Fin (2 ^ m), inSym t = inputSymAt x (inPos t).val) ↔
      ∃ inLayer, InputSortValid x hx inPos inSym inLayer := by
  set out := xorBitonicSort tapeRecKey (m + 1) true (initInLayer x hx inPos inSym)
  have hpow1 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  obtain ⟨hsurj1, hsurj2, hstrict⟩ : (∀ u, ∃ i, out u = initInLayer x hx inPos inSym i) ∧
      (∀ i, ∃ u, out u = initInLayer x hx inPos inSym i) ∧ StrictMono (tapeRecKey ∘ out) :=
    xorBitonicSort_strictMono_of_key_inj tapeRecKey _ (initInLayer_key_inj x hx inPos inSym)
  have hout : ∀ u,
      ((out u).time.val = 0 → (out u).readSym = none ∧
        ((out u).pos.val < x.length + 2 → (out u).writtenSym = inputSymAt x (out u).pos.val)) ∧
      ((out u).time.val ≠ 0 → (out u).pos.val < x.length + 2 ∧
        (out u).writtenSym = (out u).readSym ∧
        ∃ t : Fin (2 ^ m), (out u).pos.val = (inPos t).val ∧ (out u).readSym = inSym t) :=
    fun u => (hsurj1 u).elim fun i hi => hi.symm ▸ initInLayer_spec x hx inPos inSym i
  have hblank (u : Fin (2 ^ (m + 1))) (ht0 : (out u).time.val ≠ 0)
      (hdiff : ∀ _ : 0 < u.val, (out ⟨u.val - 1, by omega⟩).pos ≠ (out u).pos) :
      inputSymAt x (out u).pos.val = none := by
    have hnot : ¬(0 < (out u).pos.val ∧ (out u).pos.val < x.length + 1) := fun ⟨h0, hlt⟩ => by
      obtain ⟨u', hu'⟩ := hsurj2 ⟨(out u).pos.val - 1, by omega⟩
      have hp : (out u').pos.val = (out u).pos.val ∧ (out u').time.val = 0 := by
        rw [hu', initInLayer_lt x hx inPos inSym (show (out u).pos.val - 1 < 2 ^ m by omega),
          dite_eq_left (show (out u).pos.val - 1 < x.length by omega)]
        exact ⟨Nat.sub_add_cancel h0, rfl⟩
      have hu'_lt : u'.val < u.val := hstrict.lt_iff_lt.1 (by
        simp only [Function.comp_apply, tapeRecKey, hp.1, hp.2]
        omega)
      exact hdiff (by omega) (Fin.ext (le_antisymm (pos_le_of_tapeRecKey_le (hstrict.monotone
        (Fin.le_def.2 (show u.val - 1 ≤ u.val by omega)))) (le_of_eq_of_le hp.1.symm
          (pos_le_of_tapeRecKey_le (hstrict.monotone (show u' ≤ ⟨u.val - 1, by omega⟩ from
            Fin.le_def.2 (Nat.le_sub_one_of_lt hu'_lt)))))))
    dsimp only [inputSymAt]
    split_ifs <;> first | rfl | omega
  refine ⟨fun hread => ?_, fun ⟨inLayer, hv⟩ => ?_⟩
  · have hwr_eq : ∀ v, (out v).pos.val < x.length + 2 →
        (out v).writtenSym = inputSymAt x (out v).pos.val := fun v hv =>
      if ht : (out v).time.val = 0 then ((hout v).1 ht).2 hv
      else let ⟨_, hwr, t, hpt, hrt⟩ := (hout v).2 ht
        hwr.trans (hrt.trans ((hread t).trans (congrArg _ hpt.symm)))
    have hlast : applyBitonicLayers tapeRecKey (m + 1) true
        ((bitonicLayerParams (m + 1)).take (Fin.last (numBitonicLayers (m + 1))).val)
        (initInLayer x hx inPos inSym) = out := by
      simp only [out, xorBitonicSort, Fin.val_last, ← length_bitonicLayerParams, List.take_length]
    refine ⟨fun ℓ => applyBitonicLayers tapeRecKey (m + 1) true
        ((bitonicLayerParams (m + 1)).take ℓ.val) (initInLayer x hx inPos inSym),
      fun p => initInLayer_lt x hx inPos inSym p.isLt, fun t => by
        simpa only [applyBitonicLayers, Fin.val_zero, List.take_zero, List.foldl_nil,
          Nat.add_sub_cancel_left, Fin.eta] using initInLayer_ge x hx inPos inSym
          (i := ⟨2 ^ m + t.val, by omega⟩) (Nat.not_lt.2 (Nat.le_add_right _ _)),
      fun ℓ => applyBitonicLayers_take_succ tapeRecKey (m + 1) true _ ℓ _, ?_, ?_⟩
    · exact hlast.symm ▸ if ht : (out ⟨0, Nat.two_pow_pos _⟩).time.val = 0 then ((hout _).1 ht).1
      else let ⟨_, _, t, hpt, hrt⟩ := (hout _).2 ht
        hrt.trans ((hread t).trans ((congrArg _ hpt.symm).trans
          (hblank _ ht fun hu => absurd hu (Nat.lt_irrefl 0))))
    · intro u hu
      rw [hlast]
      dsimp only
      by_cases ht : (out ⟨u + 1, hu⟩).time.val = 0
      · have hne : (out ⟨u + 1, hu⟩).pos ≠ (out ⟨u, by omega⟩).pos := fun heq => by
          have hlt := hstrict (show (⟨u, by omega⟩ : Fin _) < ⟨u + 1, hu⟩ from Nat.lt_succ_self u)
          simp only [Function.comp_apply, tapeRecKey, heq, ht] at hlt
          omega
        exact (ite_eq_right hne).symm ▸ ((hout _).1 ht).1
      · obtain ⟨hpos_lt, _, t, hpt, hrt⟩ := (hout _).2 ht
        rw [hrt, hread t, ← hpt]
        split_ifs with hsame
        · exact hsame ▸ (hwr_eq _ (hsame ▸ hpos_lt)).symm
        · exact hblank _ ht fun _ => by simpa only [Nat.add_sub_cancel] using Ne.symm hsame
  · have hlast : inLayer (Fin.last _) = out :=
      (eq_xorBitonicSort_of_layer_step tapeRecKey inLayer hv.layer_step).trans
        (congrArg _ (funext fun i =>
          if hi : i.val < 2 ^ m then
            (hv.layer0_init ⟨i.val, hi⟩).trans (initInLayer_lt x hx inPos inSym hi).symm
          else
            ((Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi)) :
              (⟨2 ^ m + (i.val - 2 ^ m), Nat.add_sub_of_le (Nat.le_of_not_lt hi) ▸ i.isLt⟩ : Fin _)
                = i) ▸
              hv.layer0_read ⟨i.val - 2 ^ m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi)
                (by simpa only [hpow1, mul_two] using i.isLt)⟩).trans
              (initInLayer_ge x hx inPos inSym hi).symm))
    have hval : ∀ (u : ℕ) (hu : u < 2 ^ (m + 1)),
        (out ⟨u, hu⟩).pos.val < x.length + 2 →
        (out ⟨u, hu⟩).writtenSym = inputSymAt x (out ⟨u, hu⟩).pos.val := fun u => by
      induction u with
      | zero =>
        exact fun hu hpos => if ht : (out ⟨0, hu⟩).time.val = 0 then ((hout _).1 ht).2 hpos
          else ((hout _).2 ht).2.1.trans (by
            rw [← hlast, hv.sorted_first, hlast,
              hblank ⟨0, hu⟩ ht fun hu' => absurd hu' (Nat.lt_irrefl 0)])
      | succ u ih =>
        exact fun hu hpos => if ht : (out ⟨u + 1, hu⟩).time.val = 0 then ((hout _).1 ht).2 hpos
          else ((hout _).2 ht).2.1.trans (by
            rw [← hlast, hv.sorted_adj u hu, hlast]
            split_ifs with hsame
            · exact hsame ▸ ih (by omega) (hsame ▸ hpos)
            · exact (hblank ⟨u + 1, hu⟩ ht fun _ => by
                simpa only [Nat.add_sub_cancel] using Ne.symm hsame).symm)
    intro t
    obtain ⟨u, hu⟩ := hsurj2 ⟨2 ^ m + t.val, by omega⟩
    have h1 := hval u.val u.isLt
    rw [hu, initInLayer_ge x hx inPos inSym (Nat.not_lt.2 (Nat.le_add_right _ _))] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    exact h1 (inPos t).isLt

/-! ### Part 2: Finite NTM lookup table and constant-width 3-CNF primitives -/

/-- Pure finite Boolean-table summary of a fixed `MultiTapeNTM` and linear time parameters
`c₁ * n + c₂`. -/
structure LinTable where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Number of valid transitions (`≥ 1` for tables built via `LinTable.ofNTM`). -/
  numTr : ℕ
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

private theorem bound_lt_two_pow_m (n : ℕ) : tbl.c₁ * n + tbl.c₂ + n + 3 < 2 ^ tbl.m n :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem n_add_two_le_two_pow_m (n : ℕ) : n + 2 ≤ 2 ^ tbl.m n := by
  have := tbl.bound_lt_two_pow_m n
  omega

theorem time_le_two_pow_m_sub_one (n : ℕ) : tbl.c₁ * n + tbl.c₂ ≤ 2 ^ tbl.m n - 1 := by
  have := tbl.bound_lt_two_pow_m n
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
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by omega) _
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

/-- Constant-width padding variable `2 ^ B(n)` (equal to `varIdx n 0 0 0 0 0`, used only in
tautologies `[(v0, true), (v0, false), (v0, false)]`, which evaluate to `true` regardless of its
truth value). -/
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

theorem varIdx_inj (n : ℕ) {w₁ w₂ b₁ b₂ t₁ t₂ l₁ l₂ s₁ s₂ : ℕ}
    (hb₁ : b₁ < rBlk) (hb₂ : b₂ < rBlk)
    (ht₁ : t₁ < tbl.rTape) (ht₂ : t₂ < tbl.rTape)
    (hl₁ : l₁ < tbl.rLay n) (hl₂ : l₂ < tbl.rLay n)
    (hs₁ : s₁ < tbl.rSub n) (hs₂ : s₂ < tbl.rSub n)
    (heq : tbl.varIdx n w₁ b₁ t₁ l₁ s₁ = tbl.varIdx n w₂ b₂ t₂ l₂ s₂) :
    w₁ = w₂ ∧ b₁ = b₂ ∧ t₁ = t₂ ∧ l₁ = l₂ ∧ s₁ = s₂ := by
  have hr : tbl.rawVar n w₁ b₁ t₁ l₁ s₁ = tbl.rawVar n w₂ b₂ t₂ l₂ s₂ := by
    dsimp only [varIdx] at heq
    omega
  dsimp only [rawVar] at hr
  obtain ⟨hr1, hs_eq⟩ := Nat.mul_add_inj_right hs₁ hs₂ hr
  obtain ⟨hr2, hl_eq⟩ := Nat.mul_add_inj_right hl₁ hl₂ hr1
  obtain ⟨hr3, ht_eq⟩ := Nat.mul_add_inj_right ht₁ ht₂ hr2
  obtain ⟨hw_eq, hb_eq⟩ := Nat.mul_add_inj_right hb₁ hb₂ hr3
  exact ⟨hw_eq, hb_eq, ht_eq, hl_eq, hs_eq⟩

/-- Every natural in `[2 ^ B, 2 ^ (B + 1) - 1]` has exact `encNat` bit length `B + 1`. -/
private theorem length_encNat_eq_of_band {B v : ℕ} (hlo : 2 ^ B ≤ v) (hhi : v < 2 ^ (B + 1)) :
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

theorem unitCl_eval_iff (σ : ℕ → Bool) (l : Literal ℕ) :
    (unitCl l).eval σ = true ↔ σ l.1 = l.2 := by
  rcases l with ⟨v, b⟩
  simp only [unitCl, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]
  cases σ v <;> cases b <;> decide

theorem binCl_eval_iff (σ : ℕ → Bool) (l₀ l₁ : Literal ℕ) :
    (binCl l₀ l₁).eval σ = true ↔ σ l₀.1 = l₀.2 ∨ σ l₁.1 = l₁.2 := by
  rcases l₀ with ⟨v₀, b₀⟩
  rcases l₁ with ⟨v₁, b₁⟩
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
  rw [← Fin.forall_iff (p := fun off : Fin 4 => (tbl.xorCl n a b s off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, xorCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ s <;> decide

theorem xnorCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b e : ℕ) :
    (∀ off < 4, (tbl.xnorCl n a b e off).eval σ = true) ↔ σ e = (σ a == σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 4 => (tbl.xnorCl n a b e off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, xnorCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ e <;> decide

theorem andCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.andCl n a b o off).eval σ = true) ↔ σ o = (σ a && σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 3 => (tbl.andCl n a b o off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, andCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff, triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ o <;> decide

theorem orCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b o : ℕ) :
    (∀ off < 3, (tbl.orCl n a b o off).eval σ = true) ↔ σ o = (σ a || σ b) := by
  rw [← Fin.forall_iff (p := fun off : Fin 3 => (tbl.orCl n a b o off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, orCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff, triCl_eval_iff]
  cases σ a <;> cases σ b <;> cases σ o <;> decide

theorem guardEqCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (g : Literal ℕ) (a b : ℕ) :
    (∀ off < 2, (tbl.guardEqCl n g a b off).eval σ = true) ↔ (σ g.1 = !g.2 → σ a = σ b) := by
  rcases g with ⟨gv, gb⟩
  rw [← Fin.forall_iff
    (p := fun off : Fin 2 => (tbl.guardEqCl n (gv, gb) a b off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, guardEqCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, triCl_eval_iff]
  cases gb <;> cases σ gv <;> cases σ a <;> cases σ b <;> decide

theorem eqCl_eval_iff (n : ℕ) (σ : ℕ → Bool) (a b : ℕ) :
    (∀ off < 2, (tbl.eqCl n a b off).eval σ = true) ↔ σ a = σ b := by
  rw [← Fin.forall_iff (p := fun off : Fin 2 => (tbl.eqCl n a b off.val).eval σ = true)]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    and_true, eqCl, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, binCl_eval_iff]
  cases σ a <;> cases σ b <;> decide

/-- Prefix-OR 1-hot equivalence for `oneHotCl`. -/
theorem oneHotCl_eval_iff (n wire blkHot blkOr len : ℕ) (hlen : 1 ≤ len) (σ : ℕ → Bool) :
    (∀ idx < len, ∀ csel < 5, (tbl.oneHotCl n wire blkHot blkOr len idx csel).eval σ = true) ↔
      ∃ a : Fin len,
        (∀ i < len, σ (tbl.varIdx n wire blkHot 0 0 i) = decide (i = a.val)) ∧
        (∀ i < len, σ (tbl.varIdx n wire blkOr 0 0 i) = decide (a.val ≤ i)) := by
  let H := fun i => σ (tbl.varIdx n wire blkHot 0 0 i)
  let O := fun i => σ (tbl.varIdx n wire blkOr 0 0 i)
  constructor
  · intro h
    have h0 : O 0 = H 0 := by
      have c0 := h 0 (by omega) 0 (by omega)
      have c1 := h 0 (by omega) 1 (by omega)
      simp only [oneHotCl, show 0 < len by omega, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq,
        Bool.false_eq_true, binCl_eval_iff] at c0 c1
      cases hO : O 0 <;> cases hH : H 0 <;> simp_all [O, H]
    have hstep : ∀ i (hi : i + 1 < len),
        O (i + 1) = (O i || H (i + 1)) ∧ ¬(O i = true ∧ H (i + 1) = true) := fun i hi => by
      have hne : (i + 1 == 0) = false := beq_eq_false_iff_ne.2 (Nat.succ_ne_zero i)
      have c0 := h (i + 1) hi 0 (by omega)
      have c1 := h (i + 1) hi 1 (by omega)
      have c2 := h (i + 1) hi 2 (by omega)
      have c3 := h (i + 1) hi 3 (by omega)
      simp only [oneHotCl, hi, hne, ↓reduceIte, Nat.reduceBEq, Bool.false_eq_true,
        Nat.add_sub_cancel, binCl_eval_iff, triCl_eval_iff] at c0 c1 c2 c3
      cases hO1 : O (i + 1) <;> cases hO0 : O i <;> cases hH1 : H (i + 1) <;> simp_all [O, H]
    have hlast : O (len - 1) = true := by
      have c4 := h (len - 1) (by omega) 4 (by omega)
      dsimp only [oneHotCl] at c4
      rw [ite_eq_left (by omega : len - 1 < len)] at c4
      by_cases h1 : len = 1
      · subst h1
        simpa only [Nat.sub_self, beq_self_eq_true, ↓reduceIte, Nat.reduceBEq,
          Bool.false_eq_true, Nat.zero_add, Bool.and_self, unitCl_eval_iff] using c4
      · simpa only [beq_eq_false_iff_ne.2 (by omega : len - 1 ≠ 0),
          beq_iff_eq.2 (by omega : len - 1 + 1 = len), ↓reduceIte, Nat.reduceBEq,
          Bool.false_eq_true, Bool.and_self, unitCl_eval_iff] using c4
    have hO_iff : ∀ i < len, O i = true ↔ ∃ j ≤ i, H j = true := fun i => by
      induction i with
      | zero => exact fun _ => ⟨fun ho => ⟨0, le_rfl, h0 ▸ ho⟩,
          fun ⟨j, hj, hH⟩ => h0.symm ▸ (show j = 0 by omega) ▸ hH⟩
      | succ i ih =>
        intro hi
        rw [(hstep i hi).1, Bool.or_eq_true, ih (by omega)]
        exact ⟨fun h => h.elim (fun ⟨j, hj, hH⟩ => ⟨j, by omega, hH⟩)
            (fun hH => ⟨i + 1, le_rfl, hH⟩),
          fun ⟨j, hj, hH⟩ => if hji : j ≤ i then .inl ⟨j, hji, hH⟩ else .inr (by
            have : j = i + 1 := by omega
            rwa [← this])⟩
    obtain ⟨a0, ha0_le, ha0_H⟩ := (hO_iff (len - 1) (by omega)).1 hlast
    have ha0_lt : a0 < len := by omega
    have hno_two : ∀ j k, j < k → k < len → H j = true → H k = true → False := by
      intro j k hjk hk hHj hHk
      have hst := (hstep (k - 1) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at hst
      exact hst ⟨(hO_iff (k - 1) (by omega)).2 ⟨j, by omega, hHj⟩, hHk⟩
    refine ⟨⟨a0, ha0_lt⟩, fun i hi => Bool.eq_iff_iff.2 ?_, fun i hi => Bool.eq_iff_iff.2 ?_⟩
    · rw [decide_eq_true_eq]
      exact ⟨fun hHi => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hno_two i a0 hlt ha0_lt hHi ha0_H
          · exact hno_two a0 i hgt hi ha0_H hHi,
        fun heq => heq ▸ ha0_H⟩
    · rw [decide_eq_true_eq, hO_iff i hi]
      exact ⟨fun ⟨j, hj, hHj⟩ => by
          by_contra hlt
          dsimp only at hlt
          exact hno_two j a0 (by omega) ha0_lt hHj ha0_H,
        fun hle => ⟨a0, hle, ha0_H⟩⟩
  · rintro ⟨a, hH, hO⟩ idx hidx csel _
    have hHi : H idx = decide (idx = a.val) := hH idx hidx
    have hOi : O idx = decide (a.val ≤ idx) := hO idx hidx
    have ha := a.isLt
    dsimp only [oneHotCl]
    rw [ite_eq_left hidx]
    by_cases h0 : idx = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      split_ifs <;>
        simp_all [binCl_eval_iff, unitCl_eval_iff, tautCl_eval, H, O] <;> omega
    · have hOp : O (idx - 1) = decide (a.val ≤ idx - 1) := hO (idx - 1) (by omega)
      simp only [beq_eq_false_iff_ne.2 h0, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;>
        simp_all [binCl_eval_iff, triCl_eval_iff, unitCl_eval_iff, tautCl_eval, H, O] <;> omega

end LinTable

end Cslib.Complexity.TimeSpace
