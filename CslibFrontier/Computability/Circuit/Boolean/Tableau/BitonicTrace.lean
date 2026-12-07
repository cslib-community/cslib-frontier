/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat Bitonic Sorting Network and Memory-Checked `NTIME(2^m)` Trace Equivalence

This module provides the combinatorial core of Williams's Fact 3.1 quasilinear succinct 3-CNF
reduction for `NTIME(2^n)` ([Williams2014]):

1. **Flat iterative Bitonic sorting network (`bitonicLayers`, `flatBitonicLayer`,
   `flatBitonicSort`):** Lists the `m * (m + 1) / 2` layers `(stage, h)` (`0 ≤ h ≤ stage < m`)
   acting on `Fin (2 ^ m) → α` by local partner swaps between `i` and `i ± 2 ^ h` with direction
   bit `(i / 2 ^ (stage + 1)) % 2 == 0`. We prove exact pointwise equivalence with
   `Cslib.BitonicSort.sort`, immediately inheriting `flatBitonicSort_perm` and
   `monotone_flatBitonicSort` from `Cslib.BitonicSort`.
2. **Memory-checked `2^m`-step NTM trace (`BitonicTraceWitness`,
   `acceptsAtTime_iff_exists_bitonicTraceWitness`):** For any finite `k`-work-tape `MultiTapeNTM`,
   input `x : List Bool`, and `m ≥ 1` with `x.length + 2 ≤ 2 ^ m`, a computation path of length
   `2 ^ m - 1` ending halted with output `[true]` exists if and only if there exists a
   `BitonicTraceWitness` satisfying purely local step, input-read, Bitonic-layer, and sorted
   adjacent-memory constraints.

## Main definitions

* `Cslib.Circuits.Boolean.Tableau.bitonicLayers`: the `m * (m + 1) / 2` `(stage, h)` pairs of a
  `2 ^ m`-wire Bitonic sorting network.
* `Cslib.Circuits.Boolean.Tableau.flatBitonicLayer`,
  `Cslib.Circuits.Boolean.Tableau.flatBitonicSort`: flat layerwise Bitonic comparison and full sort.
* `Cslib.Circuits.Boolean.Tableau.outView`, `Cslib.Circuits.Boolean.Tableau.outViewStep`:
  3-state finite automaton tracking whether the write-only output tape is `[]`, `[true]`, or other.
* `Cslib.Circuits.Boolean.Tableau.ValidTrans`: finite type of valid running or halting transitions
  of a `MultiTapeNTM`.
* `Cslib.Circuits.Boolean.Tableau.TapeRec`, `Cslib.Circuits.Boolean.Tableau.BitonicTraceWitness`,
  `Cslib.Circuits.Boolean.Tableau.BitonicTraceWitness.Valid`: memory-checked trace witnesses.

## Main results

* `Cslib.Circuits.Boolean.Tableau.flatBitonicSort_perm`,
  `Cslib.Circuits.Boolean.Tableau.monotone_flatBitonicSort`: multiset preservation and monotonicity
  of `flatBitonicSort`.
* `Cslib.Circuits.Boolean.Tableau.acceptsAtTime_iff_exists_bitonicTraceWitness`: exact equivalence
  between `2 ^ m - 1`-step accepting NTM computation paths and valid `BitonicTraceWitness`es.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Fact 3.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.Tableau

open Turing MultiTapeNTM Cslib.BitonicSort

/-! ### Part 1: Flat Layerwise Bitonic Sorting Network -/

/-- The `m * (m + 1) / 2` layers `(stage, h)` of a `2 ^ m`-wire Bitonic sorting network, in
execution order (`stage = 0, ..., m - 1`, and for each `stage`, `h = stage, stage - 1, ..., 0`). -/
@[expose] def bitonicLayers : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d + 1 => bitonicLayers d ++ (List.range (d + 1)).map (fun s => (d, d - s))

theorem length_bitonicLayers (m : ℕ) : (bitonicLayers m).length = m * (m + 1) / 2 := by
  induction m with
  | zero => rfl
  | succ d ih =>
    simp only [bitonicLayers, List.length_append, List.length_map, List.length_range, ih]
    have hmul : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

theorem mem_bitonicLayers_bounds {m stage h : ℕ} (hmem : (stage, h) ∈ bitonicLayers m) :
    h ≤ stage ∧ stage < m := by
  induction m with
  | zero => cases hmem
  | succ d ih =>
    simp only [bitonicLayers, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with h1 | ⟨s, hs, heq⟩
    · obtain ⟨h1a, h1b⟩ := ih h1
      exact ⟨h1a, Nat.lt_succ_of_lt h1b⟩
    · injection heq with hs1 hs2
      subst hs1; subst hs2
      exact ⟨Nat.sub_le d s, Nat.lt_succ_self d⟩

theorem tri_add_lt_length_bitonicLayers {m d h : ℕ} (hd : d < m) (hh : h ≤ d) :
    d * (d + 1) / 2 + (d - h) < (bitonicLayers m).length := by
  rw [length_bitonicLayers]
  have h1 : d * (d + 1) / 2 + (d + 1) = (d + 1) * (d + 2) / 2 := by
    have hmul : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
  have h2 : (d + 1) * (d + 2) / 2 ≤ m * (m + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hd (by omega))
  omega

theorem bitonicLayers_getElem_tri {m d h : ℕ} (hd : d < m) (hh : h ≤ d) :
    (bitonicLayers m)[d * (d + 1) / 2 + (d - h)]'(tri_add_lt_length_bitonicLayers hd hh) =
      (d, h) := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [bitonicLayers]
    by_cases hdk : d < k
    · rw [List.getElem_append_left (tri_add_lt_length_bitonicLayers hdk hh)]
      exact ih hdk
    · have hdeq : d = k := by omega
      subst hdeq
      rw [List.getElem_append_right (by rw [length_bitonicLayers]; omega)]
      simp only [length_bitonicLayers, Nat.add_sub_cancel_left, List.getElem_map,
        List.getElem_range]
      congr 1; omega

theorem exists_tri_of_lt_length_bitonicLayers {m ℓ : ℕ} (hℓ : ℓ < (bitonicLayers m).length) :
    ∃ d h : ℕ, d < m ∧ h ≤ d ∧ ℓ = d * (d + 1) / 2 + (d - h) := by
  induction m with
  | zero => simp only [length_bitonicLayers] at hℓ; omega
  | succ k ih =>
    by_cases hk : ℓ < (bitonicLayers k).length
    · obtain ⟨d, h, hd, hh, heq⟩ := ih hk
      exact ⟨d, h, Nat.lt_succ_of_lt hd, hh, heq⟩
    · rw [length_bitonicLayers] at hℓ hk
      have h1 : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
      have hlt_k : ℓ < k * (k + 1) / 2 + (k + 1) := h1.symm ▸ hℓ
      let s := ℓ - k * (k + 1) / 2
      have hs_le : s ≤ k := by dsimp only [s]; omega
      refine ⟨k, k - s, Nat.lt_succ_self k, Nat.sub_le k s, ?_⟩
      dsimp only [s]; omega

/-- Partner index of `i < 2 ^ m` at bit position `h < m`: flips bit `h` (adding `2 ^ h` if bit `h`
is `0`, subtracting `2 ^ h` if bit `h` is `1`). -/
@[expose] def bitonicPartner (h i : ℕ) : ℕ :=
  if (i / 2 ^ h) % 2 = 0 then i + 2 ^ h else i - 2 ^ h

theorem bitonicPartner_lt {m h i : ℕ} (hh : h < m) (hi : i < 2 ^ m) :
    bitonicPartner h i < 2 ^ m := by
  dsimp only [bitonicPartner]
  split_ifs with hbit
  · have hdiv : i / 2 ^ h < 2 ^ (m - h) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← Nat.pow_add, Nat.sub_add_cancel hh.le]
      exact hi
    have hpow_ge : 2 ≤ 2 ^ (m - h) := by
      have : 1 ≤ m - h := by omega
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m - h) := Nat.pow_le_pow_right (by omega) this
    have heven_pow : 2 ∣ 2 ^ (m - h) := by
      have : 1 ≤ m - h := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' this
      rw [hr, pow_succ]
      exact dvd_mul_left 2 _
    have hdiv_succ : i / 2 ^ h + 1 < 2 ^ (m - h) := by omega
    have hlt_mul : (i / 2 ^ h + 1) * 2 ^ h + i % 2 ^ h < 2 ^ (m - h) * 2 ^ h := by
      have hmod : i % 2 ^ h < 2 ^ h := Nat.mod_lt i (Nat.two_pow_pos h)
      have h1 : (i / 2 ^ h + 2) * 2 ^ h ≤ 2 ^ (m - h) * 2 ^ h :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hpow_eq : 2 ^ (m - h) * 2 ^ h = 2 ^ m := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hh.le]
    have hdiv_mod : i = (i / 2 ^ h) * 2 ^ h + i % 2 ^ h := by
      rw [mul_comm]; exact (Nat.div_add_mod i (2 ^ h)).symm
    linarith
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi

theorem bitonicPartner_eq_xor (h i : ℕ) : bitonicPartner h i = i ^^^ 2 ^ h := by
  induction h generalizing i with
  | zero =>
    dsimp only [bitonicPartner]
    simp only [pow_zero, Nat.div_one]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_xor]
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · rw [ite_eq_left h0]
      cases b with
      | zero =>
        simp only [Nat.testBit_zero]
        rw [Nat.add_mod, h0]; decide
      | succ b =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (i + 1) / 2 = i / 2 := by omega
        have h1div : (1 : ℕ) / 2 = 0 := rfl
        rw [hdiv, h1div, Nat.zero_testBit, Bool.xor_false]
    · rw [ite_eq_right (by omega : i % 2 ≠ 0)]
      cases b with
      | zero =>
        simp only [Nat.testBit_zero]
        have hm : (i - 1) % 2 = 0 := by omega
        rw [hm, h1]; decide
      | succ b =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (i - 1) / 2 = i / 2 := by omega
        have h1div : (1 : ℕ) / 2 = 0 := rfl
        rw [hdiv, h1div, Nat.zero_testBit, Bool.xor_false]
  | succ h ih =>
    have hstep : bitonicPartner (h + 1) i = 2 * bitonicPartner h (i / 2) + i % 2 := by
      dsimp only [bitonicPartner]
      have hdiv : i / 2 ^ (h + 1) = (i / 2) / 2 ^ h := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv]
      split_ifs with hbit
      · rw [pow_succ']; omega
      · have hge : 2 ^ h ≤ i / 2 := by
          by_contra hlt; push Not at hlt; have := Nat.div_eq_of_lt hlt; omega
        rw [pow_succ']; omega
    rw [hstep, ih (i / 2)]
    apply Nat.eq_of_testBit_eq
    intro b
    cases b with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have hpow : (2 ^ (h + 1)) % 2 = 0 := by rw [pow_succ]; omega
      have hmod : (2 * (i / 2 ^^^ 2 ^ h) + i % 2) % 2 = i % 2 := by omega
      rw [hpow, hmod]
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    | succ b =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv1 : (2 * (i / 2 ^^^ 2 ^ h) + i % 2) / 2 = i / 2 ^^^ 2 ^ h := by omega
      have hdiv2 : 2 ^ (h + 1) / 2 = 2 ^ h := by rw [pow_succ]; omega
      rw [hdiv1, hdiv2, Nat.testBit_xor]

/-- Single flat Bitonic comparison layer at `(stage, h)` with global direction flag `globalAsc`
(when `stage + 1 = m`, all pairs use `globalAsc`; when `stage + 1 < m`, direction alternates by
`(i / 2 ^ (stage + 1)) % 2 = 0`). -/
@[expose] def flatBitonicLayer {α κ : Type*} [LinearOrder κ] (key : α → κ) {m : ℕ}
    (stage h : ℕ) (globalAsc : Bool) (arr : Fin (2 ^ m) → α) : Fin (2 ^ m) → α :=
  fun i =>
    if hh : h < m then
      let asc : Bool :=
        if stage + 1 = m then globalAsc else decide ((i.val / 2 ^ (stage + 1)) % 2 = 0)
      let p : Fin (2 ^ m) := ⟨bitonicPartner h i.val, bitonicPartner_lt hh i.isLt⟩
      if (i.val / 2 ^ h) % 2 = 0 then
        let swap := if asc then decide (key (arr p) < key (arr i))
                    else decide (¬key (arr p) < key (arr i))
        if swap then arr p else arr i
      else
        let swap := if asc then decide (key (arr i) < key (arr p))
                    else decide (¬key (arr i) < key (arr p))
        if swap then arr p else arr i
    else
      arr i

/-- Run a list of `(stage, h)` flat Bitonic layers in sequence. -/
@[expose] def flatBitonicRun {α κ : Type*} [LinearOrder κ] (key : α → κ) {m : ℕ}
    (layers : List (ℕ × ℕ)) (globalAsc : Bool) (arr : Fin (2 ^ m) → α) : Fin (2 ^ m) → α :=
  layers.foldl (fun cur lh => flatBitonicLayer key lh.1 lh.2 globalAsc cur) arr

/-- Full flat Bitonic sort of `2 ^ m` elements in ascending order (`globalAsc = true`). -/
@[expose] def flatBitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ) {m : ℕ}
    (arr : Fin (2 ^ m) → α) : Fin (2 ^ m) → α :=
  flatBitonicRun key (bitonicLayers m) true arr

private theorem flatBitonicRun_append {α κ : Type*} [LinearOrder κ] (key : α → κ) {m : ℕ}
    (l₁ l₂ : List (ℕ × ℕ)) (asc : Bool) (arr : Fin (2 ^ m) → α) :
    flatBitonicRun key (l₁ ++ l₂) asc arr =
      flatBitonicRun key l₂ asc (flatBitonicRun key l₁ asc arr) :=
  List.foldl_append

/-- Equivalence between `Fin (arity d)` and `Fin (2 ^ d)`. -/
private def finArityEquiv (d : ℕ) : Fin (arity d) ≃ Fin (2 ^ d) :=
  finCongr (arity_eq_two_pow d)

/-- Split `Fin (2 ^ (d + 1)) → α` into left and right halves of length `2 ^ d`. -/
private def leftHalf {α : Type*} {d : ℕ} (a : Fin (2 ^ (d + 1)) → α) : Fin (2 ^ d) → α :=
  fun i => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [pow_succ]; omega)⟩

private def rightHalf {α : Type*} {d : ℕ} (a : Fin (2 ^ (d + 1)) → α) : Fin (2 ^ d) → α :=
  fun i => a ⟨2 ^ d + i.val, by rw [pow_succ]; omega⟩

private theorem compareLayer_castAdd {α κ : Type*} [LinearOrder κ] (key : α → κ) {n : ℕ}
    (asc : Bool) (input : Fin (n + n) → α) (u : Fin n) :
    BitonicSort.compareLayer key asc input (Fin.castAdd n u) =
      if (if asc then key (input (Fin.natAdd n u)) < key (input (Fin.castAdd n u))
          else ¬key (input (Fin.natAdd n u)) < key (input (Fin.castAdd n u)))
      then input (Fin.natAdd n u) else input (Fin.castAdd n u) := by
  dsimp only [BitonicSort.compareLayer, BitonicSort.compareLayer.source, Function.comp_apply]
  rw [Fin.addCases_left]
  split_ifs <;> rfl

private theorem compareLayer_natAdd {α κ : Type*} [LinearOrder κ] (key : α → κ) {n : ℕ}
    (asc : Bool) (input : Fin (n + n) → α) (u : Fin n) :
    BitonicSort.compareLayer key asc input (Fin.natAdd n u) =
      if (if asc then key (input (Fin.natAdd n u)) < key (input (Fin.castAdd n u))
          else ¬key (input (Fin.natAdd n u)) < key (input (Fin.castAdd n u)))
      then input (Fin.castAdd n u) else input (Fin.natAdd n u) := by
  dsimp only [BitonicSort.compareLayer, BitonicSort.compareLayer.source, Function.comp_apply]
  rw [Fin.addCases_right]
  split_ifs <;> rfl

/-- Merging layers `h = d, d - 1, ..., 0` at `stage = d` with constant direction `asc` agrees
pointwise with `BitonicSort.merge key (d + 1) asc`. -/
private theorem flatBitonicRun_merge_eq {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    ∀ (d : ℕ) (asc : Bool) (arr : Fin (2 ^ d) → α) (i : Fin (2 ^ d)),
      flatBitonicRun key ((List.range d).map (fun s => (d - 1, d - 1 - s))) asc arr i =
        BitonicSort.merge key d asc (arr ∘ finArityEquiv d) ((finArityEquiv d).symm i) := by
  intro d
  induction d with
  | zero =>
    intro asc arr i
    simp only [List.range_zero, List.map_nil, flatBitonicRun, List.foldl_nil,
      BitonicSort.merge, Function.comp_apply, Equiv.apply_symm_apply]
  | succ d ih =>
    intro asc arr i
    -- Split off the first layer `s = 0`, i.e. `(stage, h) = (d, d)`
    simp only [Nat.add_sub_cancel]
    have hrange : (List.range (d + 1)).map (fun s => (d, d - s)) =
        (d, d) :: (List.range d).map (fun s => (d, d - 1 - s)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      dsimp only [Function.comp_apply]
      congr 1; omega
    rw [hrange]
    dsimp only [flatBitonicRun]
    rw [List.foldl_cons]
    set arr₁ := flatBitonicLayer key d d asc arr
    -- Show `arr₁` matches `compareLayer` on `arr`
    have harr₁_left : ∀ j : Fin (2 ^ d),
        leftHalf arr₁ j =
          BitonicSort.compareLayer key asc (arr ∘ finArityEquiv (d + 1))
            (Fin.castAdd (arity d) ((finArityEquiv d).symm j)) := by
      intro j
      have hj_lt : j.val < 2 ^ d := j.isLt
      have hdiv0 : j.val / 2 ^ d = 0 := Nat.div_eq_of_lt hj_lt
      have hpart : bitonicPartner d j.val = j.val + 2 ^ d := by
        simp only [bitonicPartner, hdiv0, Nat.zero_mod, ↓reduceIte]
      have hl : arr₁ ⟨j.val, by rw [pow_succ]; omega⟩ =
          if (if asc then decide (key (arr ⟨j.val + 2 ^ d, by rw [pow_succ]; omega⟩) <
                key (arr ⟨j.val, by rw [pow_succ]; omega⟩))
              else decide (¬key (arr ⟨j.val + 2 ^ d, by rw [pow_succ]; omega⟩) <
                key (arr ⟨j.val, by rw [pow_succ]; omega⟩)))
          then arr ⟨j.val + 2 ^ d, by rw [pow_succ]; omega⟩
          else arr ⟨j.val, by rw [pow_succ]; omega⟩ := by
        dsimp only [arr₁, flatBitonicLayer]
        simp only [Nat.lt_succ_self, ↓reduceDIte, ↓reduceIte, hdiv0, Nat.zero_mod]
        congr 1 <;> simp only [hpart]
      dsimp only [leftHalf]
      let f : Fin (arity d + arity d) → α := arr ∘ finArityEquiv (d + 1)
      change arr₁ ⟨j.val, by rw [pow_succ]; omega⟩ =
        BitonicSort.compareLayer key asc f (Fin.castAdd (arity d) ((finArityEquiv d).symm j))
      rw [hl, compareLayer_castAdd]
      have hnat_eq : f (Fin.natAdd (arity d) ((finArityEquiv d).symm j)) =
          arr ⟨j.val + 2 ^ d, by rw [pow_succ]; omega⟩ :=
        congrArg arr (Fin.ext (by
          change arity d + j.val = j.val + 2 ^ d; rw [arity_eq_two_pow]; omega))
      have hcast_left : f (Fin.castAdd (arity d) ((finArityEquiv d).symm j)) =
          arr ⟨j.val, by rw [pow_succ]; omega⟩ := rfl
      rw [hnat_eq, hcast_left]
      cases asc <;> by_cases hcmp : key (arr ⟨j.val + 2 ^ d, by rw [pow_succ]; omega⟩) <
          key (arr ⟨j.val, by rw [pow_succ]; omega⟩) <;>
        simp only [hcmp, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          not_true_eq_false, not_false_eq_true]
    have harr₁_right : ∀ j : Fin (2 ^ d),
        rightHalf arr₁ j =
          BitonicSort.compareLayer key asc (arr ∘ finArityEquiv (d + 1))
            (Fin.natAdd (arity d) ((finArityEquiv d).symm j)) := by
      intro j
      have hj_lt : j.val < 2 ^ d := j.isLt
      have hdiv1 : (2 ^ d + j.val) / 2 ^ d = 1 := by
        rw [add_comm, Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hj_lt]
      have hpart : bitonicPartner d (2 ^ d + j.val) = j.val := by
        simp only [bitonicPartner, hdiv1, show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte]
        omega
      have hr : arr₁ ⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩ =
          if (if asc then decide (key (arr ⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩) <
                key (arr ⟨j.val, by rw [pow_succ]; omega⟩))
              else decide (¬key (arr ⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩) <
                key (arr ⟨j.val, by rw [pow_succ]; omega⟩)))
          then arr ⟨j.val, by rw [pow_succ]; omega⟩
          else arr ⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩ := by
        dsimp only [arr₁, flatBitonicLayer]
        simp only [Nat.lt_succ_self, ↓reduceDIte, ↓reduceIte, hdiv1,
          show (1 : ℕ) % 2 ≠ 0 by decide]
        congr 1 <;> simp only [hpart]
      dsimp only [rightHalf]
      let f : Fin (arity d + arity d) → α := arr ∘ finArityEquiv (d + 1)
      change arr₁ ⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩ =
        BitonicSort.compareLayer key asc f (Fin.natAdd (arity d) ((finArityEquiv d).symm j))
      rw [hr, compareLayer_natAdd]
      have hnat_eq : f (Fin.natAdd (arity d) ((finArityEquiv d).symm j)) =
          arr ⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩ :=
        congrArg arr (Fin.ext (by
          change arity d + j.val = 2 ^ d + j.val; rw [arity_eq_two_pow]))
      have hcast_left : f (Fin.castAdd (arity d) ((finArityEquiv d).symm j)) =
          arr ⟨j.val, by rw [pow_succ]; omega⟩ := rfl
      rw [hnat_eq, hcast_left]
      cases asc <;> by_cases hcmp : key (arr ⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩) <
          key (arr ⟨j.val, by rw [pow_succ]; omega⟩) <;>
        simp only [hcmp, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          not_true_eq_false, not_false_eq_true]
    have hstep_split : ∀ (ls : List ℕ) (hls : ∀ h ∈ ls, h < d) (cur : Fin (2 ^ (d + 1)) → α),
        leftHalf (flatBitonicRun key (ls.map fun h => (d, h)) asc cur) =
          flatBitonicRun key (ls.map fun h => (d - 1, h)) asc (leftHalf cur) ∧
        rightHalf (flatBitonicRun key (ls.map fun h => (d, h)) asc cur) =
          flatBitonicRun key (ls.map fun h => (d - 1, h)) asc (rightHalf cur) := by
      intro ls
      induction ls with
      | nil => intro _ cur; exact ⟨rfl, rfl⟩
      | cons h tl ihl =>
        intro hls cur
        have hh : h < d := hls h List.mem_cons_self
        have htl : ∀ h' ∈ tl, h' < d := fun h' hh' => hls h' (List.mem_cons_of_mem _ hh')
        have hone_l : leftHalf (flatBitonicLayer key d h asc cur) =
            flatBitonicLayer key (d - 1) h asc (leftHalf cur) := by
          funext j
          dsimp only [leftHalf, flatBitonicLayer]
          have hh1 : h < d + 1 := Nat.lt_succ_of_lt hh
          have hd1 : d - 1 + 1 = d := by omega
          simp only [hh, hh1, hd1, ↓reduceDIte, ↓reduceIte]
          rfl
        have hone_r : rightHalf (flatBitonicLayer key d h asc cur) =
            flatBitonicLayer key (d - 1) h asc (rightHalf cur) := by
          funext j
          dsimp only [rightHalf, flatBitonicLayer]
          have hh1 : h < d + 1 := Nat.lt_succ_of_lt hh
          have hd1 : d - 1 + 1 = d := by omega
          have hdiv_r : (2 ^ d + j.val) / 2 ^ h % 2 = j.val / 2 ^ h % 2 := by
            have h1 : (2 ^ d + j.val) / 2 ^ h =
                (2 ^ h * 2 ^ (d - h) + j.val) / 2 ^ h := by
              congr 1; congr 1; rw [← Nat.pow_add, Nat.add_sub_cancel' hh.le]
            rw [h1, Nat.mul_add_div (Nat.two_pow_pos h)]
            have heven : 2 ^ (d - h) % 2 = 0 := by
              have : 1 ≤ d - h := by omega
              obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' this
              rw [hr, pow_succ]; omega
            omega
          have hpart_r : bitonicPartner h (2 ^ d + j.val) = 2 ^ d + bitonicPartner h j.val := by
            dsimp only [bitonicPartner]
            rw [hdiv_r]
            split_ifs with hbit
            · omega
            · have hge : 2 ^ h ≤ j.val := by
                by_contra hlt
                push Not at hlt
                have := Nat.div_eq_of_lt hlt
                omega
              omega
          have hcur_eq : cur ⟨bitonicPartner h (2 ^ d + j.val),
              bitonicPartner_lt hh1 (by rw [pow_succ]; omega)⟩ =
              cur ⟨2 ^ d + bitonicPartner h j.val,
                by have := bitonicPartner_lt hh j.isLt; rw [pow_succ]; omega⟩ :=
            congrArg cur (Fin.ext hpart_r)
          simp only [hh, hh1, hd1, ↓reduceDIte, ↓reduceIte, hdiv_r, hcur_eq]
          rfl
        dsimp only [flatBitonicRun]
        rw [List.map_cons, List.foldl_cons, List.map_cons, List.foldl_cons]
        have ⟨hL, hR⟩ := ihl htl (flatBitonicLayer key d h asc cur)
        exact ⟨hL.trans (congrArg _ hone_l), hR.trans (congrArg _ hone_r)⟩
    have hmap_eq : (List.range d).map (fun s => (d, d - 1 - s)) =
        ((List.range d).map (fun s => d - 1 - s)).map (fun h => (d, h)) := by
      rw [List.map_map]; rfl
    have hmap_eq' : (List.range d).map (fun s => (d - 1, d - 1 - s)) =
        ((List.range d).map (fun s => d - 1 - s)).map (fun h => (d - 1, h)) := by
      rw [List.map_map]; rfl
    have hls_lt : ∀ h ∈ (List.range d).map (fun s => d - 1 - s), h < d := by
      intro h hh
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hh
      rw [List.mem_range] at hs
      omega
    obtain ⟨hL, hR⟩ := hstep_split _ hls_lt arr₁
    rw [← hmap_eq, ← hmap_eq'] at hL hR
    change flatBitonicRun key ((List.range d).map (fun s => (d, d - 1 - s))) asc arr₁ i = _
    by_cases hi : i.val < 2 ^ d
    · let j : Fin (2 ^ d) := ⟨i.val, hi⟩
      have hres := congr_fun hL j
      dsimp only [leftHalf] at hres
      rw [hres, ih asc (leftHalf arr₁) j]
      simp only [BitonicSort.merge, Fin.append]
      have hsym : (finArityEquiv (d + 1)).symm i =
          Fin.castAdd (arity d) ((finArityEquiv d).symm j) := Fin.ext rfl
      rw [hsym, Fin.addCases_left]
      congr 1
      funext u
      have hu := harr₁_left (finArityEquiv d u)
      dsimp only [Function.comp_apply]
      rwa [Equiv.symm_apply_apply] at hu
    · let j : Fin (2 ^ d) :=
        ⟨i.val - 2 ^ d, by
          have := i.isLt
          have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
          omega⟩
      have hi_eq : (⟨2 ^ d + j.val, by rw [pow_succ]; omega⟩ : Fin (2 ^ (d + 1))) = i := by
        apply Fin.ext; dsimp only [j]; omega
      have hres := congr_fun hR j
      dsimp only [rightHalf] at hres
      rw [hi_eq] at hres
      rw [hres, ih asc (rightHalf arr₁) j]
      simp only [BitonicSort.merge, Fin.append]
      have hsym : (finArityEquiv (d + 1)).symm i =
          Fin.natAdd (arity d) ((finArityEquiv d).symm j) := by
        apply Fin.ext; change i.val = arity d + (i.val - 2 ^ d); rw [arity_eq_two_pow]; omega
      rw [hsym, Fin.addCases_right]
      congr 1
      funext u
      have hu := harr₁_right (finArityEquiv d u)
      dsimp only [Function.comp_apply]
      rwa [Equiv.symm_apply_apply] at hu

private theorem flatBitonicRun_eq_sort {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    ∀ (m : ℕ) (asc : Bool) (arr : Fin (2 ^ m) → α) (i : Fin (2 ^ m)),
      flatBitonicRun key (bitonicLayers m) asc arr i =
        BitonicSort.sort key m asc (arr ∘ finArityEquiv m) ((finArityEquiv m).symm i) := by
  intro m
  induction m with
  | zero =>
    intro asc arr i
    simp only [bitonicLayers, flatBitonicRun, List.foldl_nil, BitonicSort.sort,
      Function.comp_apply, Equiv.apply_symm_apply]
  | succ d ih =>
    intro asc arr i
    simp only [bitonicLayers]
    rw [flatBitonicRun_append]
    have hsplit : ∀ (ls : List (ℕ × ℕ)) (hls : ∀ p ∈ ls, p.2 ≤ p.1 ∧ p.1 < d)
        (cur : Fin (2 ^ (d + 1)) → α),
        leftHalf (flatBitonicRun key ls asc cur) =
          flatBitonicRun key ls true (leftHalf cur) ∧
        rightHalf (flatBitonicRun key ls asc cur) =
          flatBitonicRun key ls false (rightHalf cur) := by
      intro ls
      induction ls with
      | nil => intro _ cur; exact ⟨rfl, rfl⟩
      | cons p tl ihl =>
        intro hls cur
        obtain ⟨hp_le, hp_lt⟩ := hls p List.mem_cons_self
        have htl : ∀ p' ∈ tl, p'.2 ≤ p'.1 ∧ p'.1 < d := fun p' hp' =>
          hls p' (List.mem_cons_of_mem _ hp')
        have hh_lt : p.2 < d := Nat.lt_of_le_of_lt hp_le hp_lt
        have hh1 : p.2 < d + 1 := Nat.lt_succ_of_lt hh_lt
        have hst_ne : p.1 + 1 ≠ d + 1 := by omega
        have hone_l : leftHalf (flatBitonicLayer key p.1 p.2 asc cur) =
            flatBitonicLayer key p.1 p.2 true (leftHalf cur) := by
          funext j
          dsimp only [leftHalf, flatBitonicLayer]
          simp only [hh_lt, hh1, hst_ne, ↓reduceDIte, ↓reduceIte]
          by_cases htop : p.1 + 1 = d
          · have hdiv0 : j.val / 2 ^ d = 0 := Nat.div_eq_of_lt j.isLt
            simp only [htop, hdiv0, Nat.zero_mod, decide_true, ↓reduceIte]
            rfl
          · simp only [htop, ↓reduceIte]
            rfl
        have hone_r : rightHalf (flatBitonicLayer key p.1 p.2 asc cur) =
            flatBitonicLayer key p.1 p.2 false (rightHalf cur) := by
          funext j
          dsimp only [rightHalf, flatBitonicLayer]
          have hdiv_h : (2 ^ d + j.val) / 2 ^ p.2 % 2 = j.val / 2 ^ p.2 % 2 := by
            have h1 : (2 ^ d + j.val) / 2 ^ p.2 =
                (2 ^ p.2 * 2 ^ (d - p.2) + j.val) / 2 ^ p.2 := by
              congr 1; congr 1; rw [← Nat.pow_add, Nat.add_sub_cancel' hh_lt.le]
            rw [h1, Nat.mul_add_div (Nat.two_pow_pos p.2)]
            have heven : 2 ^ (d - p.2) % 2 = 0 := by
              have : 1 ≤ d - p.2 := by omega
              obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' this
              rw [hr, pow_succ]; omega
            omega
          have hpart_r : bitonicPartner p.2 (2 ^ d + j.val) = 2 ^ d + bitonicPartner p.2 j.val := by
            dsimp only [bitonicPartner]
            rw [hdiv_h]
            split_ifs with hbit
            · omega
            · have hge : 2 ^ p.2 ≤ j.val := by
                by_contra hlt; push Not at hlt; have := Nat.div_eq_of_lt hlt; omega
              omega
          have hcur_eq : cur ⟨bitonicPartner p.2 (2 ^ d + j.val),
              bitonicPartner_lt hh1 (by rw [pow_succ]; omega)⟩ =
              cur ⟨2 ^ d + bitonicPartner p.2 j.val,
                by have := bitonicPartner_lt hh_lt j.isLt; rw [pow_succ]; omega⟩ :=
            congrArg cur (Fin.ext hpart_r)
          simp only [hh_lt, hh1, hst_ne, ↓reduceDIte, ↓reduceIte, hdiv_h, hcur_eq]
          by_cases htop : p.1 + 1 = d
          · have hdiv1 : (2 ^ d + j.val) / 2 ^ d = 1 := by
              rw [add_comm, Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt j.isLt]
            simp only [htop, hdiv1, show (1 : ℕ) % 2 ≠ 0 by decide, decide_false, ↓reduceIte]
            rfl
          · have hst_lt : p.1 + 1 < d := by omega
            have hdiv_s : (2 ^ d + j.val) / 2 ^ (p.1 + 1) % 2 = j.val / 2 ^ (p.1 + 1) % 2 := by
              have h1 : (2 ^ d + j.val) / 2 ^ (p.1 + 1) =
                  (2 ^ (p.1 + 1) * 2 ^ (d - (p.1 + 1)) + j.val) / 2 ^ (p.1 + 1) := by
                congr 1; congr 1; rw [← Nat.pow_add, Nat.add_sub_cancel' hst_lt.le]
              rw [h1, Nat.mul_add_div (Nat.two_pow_pos (p.1 + 1))]
              have heven : 2 ^ (d - (p.1 + 1)) % 2 = 0 := by
                have : 1 ≤ d - (p.1 + 1) := by omega
                obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' this
                rw [hr, pow_succ]; omega
              omega
            simp only [htop, hdiv_s, ↓reduceIte]
            rfl
        dsimp only [flatBitonicRun]
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        have ⟨hL, hR⟩ := ihl htl (flatBitonicLayer key p.1 p.2 asc cur)
        exact ⟨hL.trans (congrArg _ hone_l), hR.trans (congrArg _ hone_r)⟩
    obtain ⟨hL, hR⟩ := hsplit (bitonicLayers d) (fun _ hp => mem_bitonicLayers_bounds hp) arr
    set arr₁ := flatBitonicRun key (bitonicLayers d) asc arr
    have hmerge := flatBitonicRun_merge_eq key (d + 1) asc arr₁ i
    simp only [Nat.add_sub_cancel] at hmerge
    rw [hmerge]
    simp only [BitonicSort.sort]
    congr 1
    funext u
    cases u using Fin.addCases with
    | left u =>
      simp only [Fin.append_left]
      change arr₁ (finArityEquiv (d + 1) (Fin.castAdd (arity d) u)) = _
      have h1 : arr₁ (finArityEquiv (d + 1) (Fin.castAdd (arity d) u)) =
          leftHalf arr₁ (finArityEquiv d u) := rfl
      rw [h1, hL, ih true (leftHalf arr) (finArityEquiv d u), Equiv.symm_apply_apply]
      rfl
    | right u =>
      simp only [Fin.append_right]
      change arr₁ (finArityEquiv (d + 1) (Fin.natAdd (arity d) u)) = _
      have h1 : arr₁ (finArityEquiv (d + 1) (Fin.natAdd (arity d) u)) =
          rightHalf arr₁ (finArityEquiv d u) := by
        dsimp only [rightHalf, finArityEquiv, finCongr_apply]
        congr 1; apply Fin.ext; exact congrArg (· + u.val) (arity_eq_two_pow d)
      rw [h1, hR, ih false (rightHalf arr) (finArityEquiv d u), Equiv.symm_apply_apply]
      congr 1
      funext v
      dsimp only [rightHalf, Function.comp_apply, finArityEquiv, finCongr_apply]
      congr 1; apply Fin.ext; exact congrArg (· + v.val) (arity_eq_two_pow d).symm

private theorem perm_ofFn_cast {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin n₂ → α) :
    (List.ofFn (f ∘ Fin.cast h)).Perm (List.ofFn f) := by
  subst h; exact List.Perm.refl _

/-- `flatBitonicSort` preserves the multiset of complete records. -/
theorem flatBitonicSort_perm {α κ : Type*} [LinearOrder κ] (key : α → κ) {m : ℕ}
    (arr : Fin (2 ^ m) → α) :
    (List.ofFn (flatBitonicSort key arr)).Perm (List.ofFn arr) := by
  have heq : flatBitonicSort key arr =
      BitonicSort.sort key m true (arr ∘ finArityEquiv m) ∘ (finArityEquiv m).symm :=
    funext fun i => flatBitonicRun_eq_sort key m true arr i
  rw [heq]
  have hp1 : (List.ofFn (BitonicSort.sort key m true (arr ∘ finArityEquiv m) ∘
      (finArityEquiv m).symm)).Perm (List.ofFn (BitonicSort.sort key m true
        (arr ∘ finArityEquiv m))) :=
    perm_ofFn_cast (arity_eq_two_pow m).symm _
  have hp2 : (List.ofFn (arr ∘ finArityEquiv m)).Perm (List.ofFn arr) :=
    perm_ofFn_cast (arity_eq_two_pow m) _
  exact (hp1.trans (BitonicSort.sort_perm key m true (arr ∘ finArityEquiv m))).trans hp2

/-- `flatBitonicSort` orders keys monotonically. -/
theorem monotone_flatBitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ) {m : ℕ}
    (arr : Fin (2 ^ m) → α) :
    Monotone (key ∘ flatBitonicSort key arr) := by
  intro i j hij
  simp only [Function.comp_apply, flatBitonicSort, flatBitonicRun_eq_sort]
  exact BitonicSort.monotone_sort key m (arr ∘ finArityEquiv m) hij

/-! ### Part 2: Finite Automaton for Output `[true]` and Valid NTM Transitions -/

/-- Three-state summary of the write-only output tape: `0` = `[]`, `1` = `[true]`, `2` = other. -/
@[expose] def outView : List Bool → Fin 3
  | [] => 0
  | [true] => 1
  | _ => 2

/-- One-step update of `outView` when emitting `o : Option Bool`. -/
@[expose] def outViewStep (v : Fin 3) (o : Option Bool) : Fin 3 :=
  match v, o with
  | 0, none => 0
  | 0, some true => 1
  | 0, some false => 2
  | 1, none => 1
  | 1, some _ => 2
  | 2, _ => 2

theorem outView_append_toList (l : List Bool) (o : Option Bool) :
    outView (l ++ o.toList) = outViewStep (outView l) o := by
  cases l with
  | nil => cases o with
    | none => rfl
    | some b => cases b <;> rfl
  | cons a tl =>
    cases tl with
    | nil =>
      cases a <;> cases o <;> rfl
    | cons b tl' =>
      cases o <;> simp only [Option.toList, List.cons_append, outView, outViewStep]

theorem outView_eq_one_iff (l : List Bool) : outView l = 1 ↔ l = [true] := by
  cases l with
  | nil => decide
  | cons a tl =>
    cases tl with
    | nil => cases a <;> decide
    | cons b tl' =>
      constructor
      · intro h; simp only [outView] at h; cases h
      · intro h; cases h

/-- Symbol on the read-only input tape `x` at shifted position `pos : ℕ` (`0` and `x.length + 1`
are blank, `1 ≤ pos ≤ x.length` reads `some x[pos - 1]`). -/
@[expose] def inputSymAt (x : List Bool) (pos : ℕ) : Option Bool :=
  if h1 : pos = 0 then none
  else if h2 : pos < x.length + 1 then some (x[pos - 1]'(by omega))
  else none

theorem inputSymAt_eq_cfg_inputSymbol {k : ℕ} {State : Type*} {x : List Bool}
    (cfg : Cfg k Bool State x) :
    inputSymAt x cfg.inputPos.val = cfg.inputSymbol := by
  grind [inputSymAt, Cfg.inputSymbol]

/-- Valid transition record of a `MultiTapeNTM k Bool State`: either a running step satisfying
`ntm.Tr`, or a halted self-loop (`curState = none`, no moves, no writes, no output). -/
structure ValidTrans {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State) where
  /-- Current control state (`none` for a halted self-loop). -/
  curState : Option State
  /-- Input-tape symbol read at this step (`none` for blank). -/
  inSym : Option Bool
  /-- Work-tape symbols read on all `k` work tapes. -/
  workSyms : Fin k → Option Bool
  /-- Transition action taken from `(curState, inSym, workSyms)`. -/
  action : Action k Bool State
  valid : match curState with
    | none =>
      action.state = none ∧ action.inputTape = 0 ∧ action.output = none ∧
      ∀ j, action.workTapes j = (none, 0)
    | some q => ntm.Tr q inSym workSyms action

/-- The written work-tape symbol of a transition on tape `j`: keeps `workSyms j` if the action does
not overwrite, otherwise writes the new symbol. -/
@[expose] def ValidTrans.writtenSym {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    (tr : ValidTrans ntm) (j : Fin k) : Option Bool :=
  (tr.action.workTapes j).1.getD (tr.workSyms j)

/-- A work-tape record entering the Bitonic sorting network:
`(shiftedPos, time, readSym, writtenSym)`. -/
@[ext]
structure TapeRec (m : ℕ) where
  /-- Shifted work-tape head position (`workTapePos + 2 ^ m`). -/
  pos : Fin (2 ^ (m + 1))
  /-- Execution step index. -/
  time : Fin (2 ^ m)
  /-- Symbol read at `(pos, time)`. -/
  readSym : Option Bool
  /-- Symbol written at `(pos, time)`. -/
  writtenSym : Option Bool

/-- Lexicographic key `(shiftedPos, time)` of a `TapeRec m`, encoded as a single natural number
`pos * 2 ^ m + time`. -/
@[expose] def tapeRecKey {m : ℕ} (r : TapeRec m) : ℕ :=
  r.pos.val * 2 ^ m + r.time.val

/-- Memory-checked `2 ^ m`-step witness for `ntm` on input `x`. -/
structure BitonicTraceWitness {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State)
    (x : List Bool) (m : ℕ) where
  /-- Valid transition executed at each time step `t < 2 ^ m`. -/
  trans : Fin (2 ^ m) → ValidTrans ntm
  /-- Output-tape view (`0`: empty, `1`: `[true]`, `2`: other) at each step. -/
  outV : Fin (2 ^ m) → Fin 3
  /-- Input-tape head position at each step. -/
  inPos : Fin (2 ^ m) → Fin (x.length + 2)
  /-- Shifted work-tape head position (`pos + 2 ^ m`) for each tape `j` and step. -/
  workPos : Fin k → Fin (2 ^ m) → Fin (2 ^ (m + 1))
  /-- Intermediate tape-record arrays across all layers of the bitonic sorting network. -/
  sortLayer : Fin k → Fin ((bitonicLayers m).length + 1) → Fin (2 ^ m) → TapeRec m

/-- Purely local validity predicate for `BitonicTraceWitness`. -/
structure BitonicTraceWitness.Valid {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    {x : List Bool} {m : ℕ} (hm : 1 ≤ m) (w : BitonicTraceWitness ntm x m) : Prop where
  init_state : (w.trans ⟨0, Nat.two_pow_pos m⟩).curState = some ntm.q₀
  init_outV : w.outV ⟨0, Nat.two_pow_pos m⟩ = 0
  init_inPos : w.inPos ⟨0, Nat.two_pow_pos m⟩ = 1
  init_workPos : ∀ j, (w.workPos j ⟨0, Nat.two_pow_pos m⟩).val = 2 ^ m
  accept_state : (w.trans ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩).curState = none
  accept_outV : w.outV ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩ = 1
  step_state : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
    (w.trans ⟨t + 1, ht⟩).curState = (w.trans ⟨t, by omega⟩).action.state
  step_outV : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
    w.outV ⟨t + 1, ht⟩ = outViewStep (w.outV ⟨t, by omega⟩) (w.trans ⟨t, by omega⟩).action.output
  step_inPos : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
    w.inPos ⟨t + 1, ht⟩ =
      moveInputPos (w.inPos ⟨t, by omega⟩) (w.trans ⟨t, by omega⟩).action.inputTape
  step_workPos : ∀ (j : Fin k) (t : ℕ) (ht : t + 1 < 2 ^ m),
    ((w.workPos j ⟨t + 1, ht⟩).val : ℤ) =
      ((w.workPos j ⟨t, by omega⟩).val : ℤ) + ((w.trans ⟨t, by omega⟩).action.workTapes j).2
  in_read : ∀ t : Fin (2 ^ m), (w.trans t).inSym = inputSymAt x (w.inPos t).val
  layer0 : ∀ (j : Fin k) (t : Fin (2 ^ m)),
    w.sortLayer j 0 t =
      ⟨w.workPos j t, t, (w.trans t).workSyms j, (w.trans t).writtenSym j⟩
  layer_step : ∀ (j : Fin k) (ℓ : Fin (bitonicLayers m).length),
    let lh := (bitonicLayers m)[ℓ.val]
    w.sortLayer j ℓ.succ = flatBitonicLayer tapeRecKey lh.1 lh.2 true (w.sortLayer j ℓ.castSucc)
  sorted_first : ∀ j : Fin k,
    (w.sortLayer j (Fin.last _) ⟨0, Nat.two_pow_pos m⟩).readSym = none
  sorted_adj : ∀ (j : Fin k) (u : ℕ) (hu : u + 1 < 2 ^ m),
    let prev := w.sortLayer j (Fin.last _) ⟨u, by omega⟩
    let curr := w.sortLayer j (Fin.last _) ⟨u + 1, hu⟩
    curr.readSym = if curr.pos = prev.pos then prev.writtenSym else none

/-- **Main Combinatorial Equivalence (Bitonic-Sort Memory Verification):**
For any `k`-work-tape `MultiTapeNTM`, input `x`, and `m ≥ 1`, an accepting `2 ^ m - 1`-step
computation path exists if and only if there exists a valid `BitonicTraceWitness`. -/
theorem acceptsAtTime_iff_exists_bitonicTraceWitness {k : ℕ} {State : Type*}
    (ntm : MultiTapeNTM k Bool State) (x : List Bool) {m : ℕ} (hm : 1 ≤ m) :
    (∃ p : ntm.ComputationPath x, p.time = 2 ^ m - 1 ∧ p.last.Halted ∧ p.last.output = [true]) ↔
      ∃ w : BitonicTraceWitness ntm x m, w.Valid hm := by
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  constructor
  · -- Completeness: extract a valid `BitonicTraceWitness` from an accepting `ComputationPath`
    rintro ⟨p, htime, hhalt, hout⟩
    have hlen : p.length = 2 ^ m - 1 := htime
    let hcfg : Fin (2 ^ m) → Cfg k Bool State x := fun t =>
      p.toFun ⟨t.val, by omega⟩
    have hcfg0 : hcfg ⟨0, h2m_pos⟩ = ntm.initCfg x := by
      have h0 : (⟨0, by omega⟩ : Fin (p.length + 1)) = 0 := Fin.ext rfl
      dsimp only [hcfg]; rw [h0]; exact p.head_eq
    have hcfglast : hcfg ⟨2 ^ m - 1, Nat.sub_lt h2m_pos Nat.one_pos⟩ = p.last := by
      dsimp only [hcfg, RelSeries.last]; congr 1; apply Fin.ext; simp only [Fin.val_last]; omega
    have hcfg_step : ∀ (t : ℕ) (ht : t + 1 < 2 ^ m),
        ntm.Step (hcfg ⟨t, by omega⟩) (hcfg ⟨t + 1, ht⟩) := by
      intro t ht
      have hs := p.step ⟨t, by omega⟩
      exact hs
    -- Bound work-tape head offsets `|workTapePos j| ≤ t` along `p`
    have hpos_bd : ∀ (j : Fin k) (t : Fin (2 ^ m)),
        |(hcfg t).workTapePos j| ≤ t.val := by
      intro j ⟨t, ht⟩
      induction t with
      | zero =>
        rw [hcfg0]; simp only [MultiTapeNTM.initCfg, Cfg.init, abs_zero, Nat.cast_zero, le_refl]
      | succ t ih =>
        have hstep : ntm.Step (hcfg ⟨t, by omega⟩) (hcfg ⟨t + 1, ht⟩) := hcfg_step t ht
        have hih := ih (by omega)
        rcases hq : (hcfg ⟨t, by omega⟩).state with _ | q
        · have heq := (step_of_halt hq).mp hstep
          rw [heq]; push_cast; linarith
        · simp only [MultiTapeNTM.Step, hq] at hstep
          obtain ⟨act, _, happly⟩ := hstep
          rw [happly]
          have hmv := workTapePos_apply_le act (hcfg ⟨t, by omega⟩) j
          have htri := abs_add_le ((act.apply (hcfg ⟨t, by omega⟩)).workTapePos j -
            (hcfg ⟨t, by omega⟩).workTapePos j) ((hcfg ⟨t, by omega⟩).workTapePos j)
          rw [sub_add_cancel] at htri
          push_cast; linarith
    -- Choose valid transitions at each step `t < 2 ^ m`
    have htrans_ex : ∀ t : Fin (2 ^ m), ∃ tr : ValidTrans ntm,
        tr.curState = (hcfg t).state ∧
        tr.inSym = (hcfg t).inputSymbol ∧
        tr.workSyms = (hcfg t).workTapeSymbols ∧
        (∀ ht' : t.val + 1 < 2 ^ m, tr.action.apply (hcfg t) = hcfg ⟨t.val + 1, ht'⟩) := by
      intro t
      by_cases ht' : t.val + 1 < 2 ^ m
      · have hstep : ntm.Step (hcfg t) (hcfg ⟨t.val + 1, ht'⟩) := hcfg_step t.val ht'
        rcases hq : (hcfg t).state with _ | q
        · have heq := (step_of_halt hq).mp hstep
          let haltAct : Action k Bool State := ⟨0, fun _ => (none, 0), none, none⟩
          refine ⟨⟨none, (hcfg t).inputSymbol, (hcfg t).workTapeSymbols, haltAct,
            ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩, rfl, rfl, rfl, fun _ => ?_⟩
          rw [heq]; ext <;> simp [haltAct, Action.apply, hq]
        · simp only [MultiTapeNTM.Step, hq] at hstep
          obtain ⟨act, hTr, happly⟩ := hstep
          exact ⟨⟨some q, (hcfg t).inputSymbol, (hcfg t).workTapeSymbols, act, hTr⟩,
            rfl, rfl, rfl, fun _ => happly.symm⟩
      · -- Final index `t = 2 ^ m - 1`, which is halted!
        have hlast : t = ⟨2 ^ m - 1, Nat.sub_lt h2m_pos Nat.one_pos⟩ := by
          apply Fin.ext; simp only; have := t.isLt; omega
        have hq : (hcfg t).state = none := by rw [hlast, hcfglast]; exact hhalt
        let haltAct : Action k Bool State := ⟨0, fun _ => (none, 0), none, none⟩
        exact ⟨⟨none, (hcfg t).inputSymbol, (hcfg t).workTapeSymbols, haltAct,
          ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩, hq.symm, rfl, rfl, fun h => (ht' h).elim⟩
    choose tr htr_st htr_in htr_wk htr_apply using htrans_ex
    have hpos_range : ∀ (j : Fin k) (t : Fin (2 ^ m)),
        (0 : ℤ) ≤ (hcfg t).workTapePos j + (2 ^ m : ℤ) ∧
        (hcfg t).workTapePos j + (2 ^ m : ℤ) < (2 ^ (m + 1) : ℤ) := by
      intro j t
      have hbd := abs_le.1 (hpos_bd j t)
      have ht_lt : ((t.val : ℕ) : ℤ) < (2 ^ m : ℤ) := by exact_mod_cast t.isLt
      have hpow : (2 ^ (m + 1) : ℤ) = (2 ^ m : ℤ) + (2 ^ m : ℤ) := by rw [pow_succ]; ring
      exact ⟨by linarith, by linarith⟩
    let wPos : Fin k → Fin (2 ^ m) → Fin (2 ^ (m + 1)) := fun j t =>
      ⟨((hcfg t).workTapePos j + (2 ^ m : ℤ)).toNat, by
        have ⟨hlo, hhi⟩ := hpos_range j t
        have hcoe : ((((hcfg t).workTapePos j + (2 ^ m : ℤ)).toNat : ℕ) : ℤ) =
            (hcfg t).workTapePos j + (2 ^ m : ℤ) := Int.toNat_of_nonneg hlo
        have hlt_int : ((((hcfg t).workTapePos j + (2 ^ m : ℤ)).toNat : ℕ) : ℤ) <
            ((2 ^ (m + 1) : ℕ) : ℤ) := by
          rw [hcoe]; exact_mod_cast hhi
        exact_mod_cast hlt_int⟩
    have hwPos_val : ∀ j t, ((wPos j t).val : ℤ) = (hcfg t).workTapePos j + (2 ^ m : ℤ) :=
      fun j t => Int.toNat_of_nonneg (hpos_range j t).1
    let initLayer : Fin k → Fin (2 ^ m) → TapeRec m := fun j t =>
      ⟨wPos j t, t, (tr t).workSyms j, (tr t).writtenSym j⟩
    let layers : Fin k → Fin ((bitonicLayers m).length + 1) → Fin (2 ^ m) → TapeRec m :=
      fun j ℓ => flatBitonicRun tapeRecKey ((bitonicLayers m).take ℓ.val) true (initLayer j)
    refine ⟨⟨tr, fun t => outView (hcfg t).output, fun t => (hcfg t).inputPos, wPos, layers⟩, ?_⟩
    -- Prove every validity obligation
    have hlayer_last : ∀ j, layers j (Fin.last _) = flatBitonicSort tapeRecKey (initLayer j) := by
      intro j
      dsimp only [layers, flatBitonicSort]
      rw [Fin.val_last, List.take_length]
    -- Track exact work-tape cell invariant along `hcfg`
    have hcell_inv : ∀ (j : Fin k) (z : ℤ) (t : Fin (2 ^ m)),
        (hcfg t).workTapes j z =
          if hex : ∃ t' : Fin (2 ^ m), t'.val < t.val ∧ (hcfg t').workTapePos j = z then
            (tr (Finset.max' (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t.val ∧ (hcfg t').workTapePos j = z)
              (by
                obtain ⟨t', ht'⟩ := hex
                exact ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩⟩))).writtenSym j
          else none := by
      intro j z ⟨t, ht⟩
      induction t with
      | zero =>
        rw [hcfg0]
        simp only [MultiTapeNTM.initCfg, Cfg.init, Nat.not_lt_zero, false_and, exists_false,
          ↓reduceDIte]
      | succ t ih =>
        have happ := htr_apply ⟨t, by omega⟩ ht
        have hstep_wt : (hcfg ⟨t + 1, ht⟩).workTapes j z =
            if (hcfg ⟨t, by omega⟩).workTapePos j = z then (tr ⟨t, by omega⟩).writtenSym j
            else (hcfg ⟨t, by omega⟩).workTapes j z := by
          rw [← happ, Action.apply_workTapes]
          dsimp only [ValidTrans.writtenSym]
          rw [htr_wk ⟨t, by omega⟩]
          cases hw : ((tr ⟨t, by omega⟩).action.workTapes j).1 with
          | none =>
            simp only [Option.getD_none]
            split_ifs with hz
            · rw [← hz]; rfl
            · rfl
          | some s =>
            simp only [Option.getD_some]
            by_cases hz : (hcfg ⟨t, by omega⟩).workTapePos j = z
            · rw [ite_eq_left hz, hz, Function.update_self]
            · rw [ite_eq_right hz, Function.update_of_ne (Ne.symm hz)]
        rw [hstep_wt]
        by_cases hcur : (hcfg ⟨t, by omega⟩).workTapePos j = z
        · rw [ite_eq_left hcur]
          have hex : ∃ t' : Fin (2 ^ m), t'.val < t + 1 ∧ (hcfg t').workTapePos j = z :=
            ⟨⟨t, by omega⟩, Nat.lt_succ_self t, hcur⟩
          rw [dite_eq_left hex]
          have hne : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t + 1 ∧ (hcfg t').workTapePos j = z).Nonempty :=
            ⟨⟨t, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self t, hcur⟩⟩
          have hmax : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t + 1 ∧ (hcfg t').workTapePos j = z).max' hne = ⟨t, by omega⟩ := by
            apply le_antisymm
            · apply Finset.max'_le
              intro y hy
              have hy' := (Finset.mem_filter.1 hy).2.1
              exact Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 hy')
            · exact Finset.le_max' _ _
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self t, hcur⟩)
          simp only [hmax]
        · rw [ite_eq_right hcur, ih (by omega)]
          have hfilt : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t + 1 ∧ (hcfg t').workTapePos j = z) =
              (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                t'.val < t ∧ (hcfg t').workTapePos j = z) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hpos⟩
              have hne : y.val ≠ t := fun h => hcur (by
                have : y = ⟨t, by omega⟩ := Fin.ext h; rwa [← this])
              exact ⟨by omega, hpos⟩
            · rintro ⟨hlt, hpos⟩; exact ⟨by omega, hpos⟩
          have hex_iff : (∃ t' : Fin (2 ^ m), t'.val < t + 1 ∧ (hcfg t').workTapePos j = z) ↔
              (∃ t' : Fin (2 ^ m), t'.val < t ∧ (hcfg t').workTapePos j = z) := by
            constructor
            · rintro ⟨y, hlt, hpos⟩
              have hmem : y ∈ Finset.univ.filter (fun t' : Fin (2 ^ m) =>
                  t'.val < t ∧ (hcfg t').workTapePos j = z) := by
                rw [← hfilt]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hpos⟩
              exact ⟨y, (Finset.mem_filter.1 hmem).2⟩
            · rintro ⟨y, hlt, hpos⟩; exact ⟨y, by omega, hpos⟩
          by_cases hex : ∃ t' : Fin (2 ^ m), t'.val < t ∧ (hcfg t').workTapePos j = z
          · rw [dite_eq_left hex, dite_eq_left (hex_iff.2 hex)]
            congr 2; simp only [hfilt]
          · rw [dite_eq_right hex, dite_eq_right (mt hex_iff.1 hex)]
    -- Helper: every element in `layers j (Fin.last _)` equals `initLayer j t` for some `t`,
    -- and every `initLayer j t` appears in `layers j (Fin.last _)`, strictly sorted by key.
    have hsorted_spec : ∀ (j : Fin k),
        (∀ u : Fin (2 ^ m), ∃ t : Fin (2 ^ m), layers j (Fin.last _) u = initLayer j t) ∧
        (∀ t : Fin (2 ^ m), ∃ u : Fin (2 ^ m), layers j (Fin.last _) u = initLayer j t) ∧
        StrictMono (tapeRecKey ∘ layers j (Fin.last _)) := by
      intro j
      have hperm : (List.ofFn (layers j (Fin.last _))).Perm (List.ofFn (initLayer j)) := by
        rw [hlayer_last j]; exact flatBitonicSort_perm tapeRecKey (initLayer j)
      have hmono : Monotone (tapeRecKey ∘ layers j (Fin.last _)) := by
        rw [hlayer_last j]; exact monotone_flatBitonicSort tapeRecKey (initLayer j)
      have hsurj1 : ∀ u, ∃ t, layers j (Fin.last _) u = initLayer j t := fun u => by
        have hmem : layers j (Fin.last _) u ∈ List.ofFn (initLayer j) :=
          hperm.subset (List.mem_ofFn.2 ⟨u, rfl⟩)
        obtain ⟨t, ht⟩ := List.mem_ofFn.1 hmem
        exact ⟨t, ht.symm⟩
      have hsurj2 : ∀ t, ∃ u, layers j (Fin.last _) u = initLayer j t := fun t => by
        have hmem : initLayer j t ∈ List.ofFn (layers j (Fin.last _)) :=
          hperm.symm.subset (List.mem_ofFn.2 ⟨t, rfl⟩)
        exact List.mem_ofFn.1 hmem
      have hnodup_init : (List.ofFn (initLayer j)).Nodup := by
        rw [List.nodup_ofFn]
        intro a b hab
        have htime_eq : a = b := congrArg TapeRec.time hab
        exact htime_eq
      have hnodup_sort : (List.ofFn (layers j (Fin.last _))).Nodup := hperm.nodup_iff.2 hnodup_init
      have hinj : Function.Injective (layers j (Fin.last _)) := List.nodup_ofFn.1 hnodup_sort
      have hkey_inj : Function.Injective (tapeRecKey ∘ layers j (Fin.last _)) := by
        intro u v huv
        obtain ⟨tu, htu⟩ := hsurj1 u
        obtain ⟨tv, htv⟩ := hsurj1 v
        have hkey : (wPos j tu).val * 2 ^ m + tu.val = (wPos j tv).val * 2 ^ m + tv.val := by
          simpa only [Function.comp_apply, htu, htv, tapeRecKey, initLayer] using huv
        have htuv : tu = tv := by
          apply Fin.ext
          have hmod := congrArg (· % 2 ^ m) hkey
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt tu.isLt,
            Nat.mod_eq_of_lt tv.isLt] at hmod
          exact hmod
        exact hinj (htu.trans ((congrArg (initLayer j) htuv).trans htv.symm))
      exact ⟨hsurj1, hsurj2, hmono.strictMono_of_injective hkey_inj⟩
    refine
      { init_state := by dsimp only; rw [htr_st, hcfg0]; rfl
        init_outV := by dsimp only; rw [hcfg0]; rfl
        init_inPos := by dsimp only; rw [hcfg0]; rfl
        init_workPos := fun j => by
          dsimp only
          have h := hwPos_val j ⟨0, h2m_pos⟩
          rw [hcfg0] at h; simp only [MultiTapeNTM.initCfg, Cfg.init, zero_add] at h
          exact_mod_cast h
        accept_state := by dsimp only; rw [htr_st, hcfglast]; exact hhalt
        accept_outV := by dsimp only; rw [hcfglast, hout]; rfl
        step_state := fun t ht => by dsimp only; rw [htr_st, ← htr_apply ⟨t, by omega⟩ ht]; rfl
        step_outV := fun t ht => by
          dsimp only
          rw [← htr_apply ⟨t, by omega⟩ ht, Action.apply_output, outView_append_toList]
        step_inPos := fun t ht => by dsimp only; rw [← htr_apply ⟨t, by omega⟩ ht]; rfl
        step_workPos := fun j t ht => by
          dsimp only
          rw [hwPos_val, hwPos_val, ← htr_apply ⟨t, by omega⟩ ht, Action.apply_workTapePos]; ring
        in_read := fun t => by dsimp only; rw [htr_in, inputSymAt_eq_cfg_inputSymbol]
        layer0 := fun j t => rfl
        layer_step := fun j ℓ => by
          dsimp only [layers]
          rw [Fin.val_succ, Fin.val_castSucc, List.take_succ_eq_append_getElem ℓ.isLt,
            flatBitonicRun_append]
          rfl
        sorted_first := fun j => by
          dsimp only
          obtain ⟨hsurj1, hsurj2, hstrict⟩ := hsorted_spec j
          obtain ⟨t₀, ht₀⟩ := hsurj1 ⟨0, h2m_pos⟩
          rw [ht₀]
          dsimp only [initLayer]
          rw [htr_wk t₀]
          change (hcfg t₀).workTapes j ((hcfg t₀).workTapePos j) = none
          rw [hcell_inv j ((hcfg t₀).workTapePos j) t₀]
          refine dite_eq_right ?_
          rintro ⟨t', ht'_lt, ht'_pos⟩
          obtain ⟨u', hu'⟩ := hsurj2 t'
          have hpos_eq : wPos j t' = wPos j t₀ := by
            ext; have h1 := hwPos_val j t'; have h2 := hwPos_val j t₀
            have : ((wPos j t').val : ℤ) = ((wPos j t₀).val : ℤ) := by linarith
            exact_mod_cast this
          have hkey_lt : tapeRecKey (layers j (Fin.last _) u') <
              tapeRecKey (layers j (Fin.last _) ⟨0, h2m_pos⟩) := by
            rw [hu', ht₀]; dsimp only [initLayer, tapeRecKey]; rw [hpos_eq]; omega
          have hu'_lt : u' < ⟨0, h2m_pos⟩ := hstrict.lt_iff_lt.1 hkey_lt
          exact Nat.not_lt_zero u'.val hu'_lt
        sorted_adj := fun j u hu => by
          dsimp only
          obtain ⟨hsurj1, hsurj2, hstrict⟩ := hsorted_spec j
          obtain ⟨t₁, ht₁⟩ := hsurj1 ⟨u, by omega⟩
          obtain ⟨t₂, ht₂⟩ := hsurj1 ⟨u + 1, hu⟩
          rw [ht₁, ht₂]
          dsimp only [initLayer]
          rw [htr_wk t₂]
          change (hcfg t₂).workTapes j ((hcfg t₂).workTapePos j) = _
          rw [hcell_inv j ((hcfg t₂).workTapePos j) t₂]
          by_cases hsame : wPos j t₂ = wPos j t₁
          · rw [ite_eq_left hsame]
            have hpos_eq : (hcfg t₁).workTapePos j = (hcfg t₂).workTapePos j := by
              have h1 := hwPos_val j t₁; have h2 := hwPos_val j t₂
              have hv : ((wPos j t₂).val : ℤ) = ((wPos j t₁).val : ℤ) := by
                exact_mod_cast congrArg Fin.val hsame
              linarith
            have hkey_lt : tapeRecKey (initLayer j t₁) < tapeRecKey (initLayer j t₂) := by
              rw [← ht₁, ← ht₂]
              exact hstrict (show (⟨u, by omega⟩ : Fin (2 ^ m)) < ⟨u + 1, hu⟩ from
                Nat.lt_succ_self u)
            have ht1_lt : t₁.val < t₂.val := by
              dsimp only [initLayer, tapeRecKey] at hkey_lt
              rw [hsame] at hkey_lt; omega
            have hex : ∃ t' : Fin (2 ^ m), t'.val < t₂.val ∧
                (hcfg t').workTapePos j = (hcfg t₂).workTapePos j := ⟨t₁, ht1_lt, hpos_eq⟩
            rw [dite_eq_left hex]
            have hne : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                t'.val < t₂.val ∧ (hcfg t').workTapePos j = (hcfg t₂).workTapePos j).Nonempty :=
              ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1_lt, hpos_eq⟩⟩
            have hmax : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                t'.val < t₂.val ∧ (hcfg t').workTapePos j = (hcfg t₂).workTapePos j).max' hne =
                t₁ := by
              apply le_antisymm
              · apply Finset.max'_le
                intro t' ht'
                obtain ⟨ht'_lt, ht'_pos⟩ := (Finset.mem_filter.1 ht').2
                obtain ⟨u', hu'⟩ := hsurj2 t'
                have hw_eq : wPos j t' = wPos j t₂ := by
                  ext; have h1 := hwPos_val j t'; have h2 := hwPos_val j t₂
                  have : ((wPos j t').val : ℤ) = ((wPos j t₂).val : ℤ) := by linarith
                  exact_mod_cast this
                have hlt2 : tapeRecKey (layers j (Fin.last _) u') <
                    tapeRecKey (layers j (Fin.last _) ⟨u + 1, hu⟩) := by
                  rw [hu', ht₂]; dsimp only [initLayer, tapeRecKey]; rw [hw_eq]; omega
                have hu'_lt : u'.val < u + 1 := hstrict.lt_iff_lt.1 hlt2
                have hu'_le : u' ≤ ⟨u, by omega⟩ := Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 hu'_lt)
                have hle1 : tapeRecKey (layers j (Fin.last _) u') ≤
                    tapeRecKey (layers j (Fin.last _) ⟨u, by omega⟩) :=
                  hstrict.monotone hu'_le
                rw [hu', ht₁] at hle1
                dsimp only [initLayer, tapeRecKey] at hle1
                rw [hw_eq, hsame] at hle1
                exact Fin.mk_le_mk.2 (by omega)
              · exact Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1_lt, hpos_eq⟩)
            simp only [hmax]
          · rw [ite_eq_right hsame]
            refine dite_eq_right ?_
            rintro ⟨t', ht'_lt, ht'_pos⟩
            obtain ⟨u', hu'⟩ := hsurj2 t'
            have hw_eq : wPos j t' = wPos j t₂ := by
              ext; have h1 := hwPos_val j t'; have h2 := hwPos_val j t₂
              have : ((wPos j t').val : ℤ) = ((wPos j t₂).val : ℤ) := by linarith
              exact_mod_cast this
            have hlt2 : tapeRecKey (layers j (Fin.last _) u') <
                tapeRecKey (layers j (Fin.last _) ⟨u + 1, hu⟩) := by
              rw [hu', ht₂]; dsimp only [initLayer, tapeRecKey]; rw [hw_eq]; omega
            have hu'_lt : u'.val < u + 1 := hstrict.lt_iff_lt.1 hlt2
            have hu'_le : u' ≤ ⟨u, by omega⟩ := Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 hu'_lt)
            have hle1 : tapeRecKey (layers j (Fin.last _) u') ≤
                tapeRecKey (layers j (Fin.last _) ⟨u, by omega⟩) :=
              hstrict.monotone hu'_le
            have hlt12 : tapeRecKey (layers j (Fin.last _) ⟨u, by omega⟩) <
                tapeRecKey (layers j (Fin.last _) ⟨u + 1, hu⟩) :=
              hstrict (Nat.lt_succ_self u)
            rw [hu', ht₁] at hle1
            rw [ht₁, ht₂] at hlt12
            dsimp only [initLayer, tapeRecKey] at hle1 hlt12
            rw [hw_eq] at hle1
            have hdiv1 : (wPos j t₂).val ≤ (wPos j t₁).val := by
              have := t₁.isLt; nlinarith
            have hdiv2 : (wPos j t₁).val ≤ (wPos j t₂).val := by
              have := t₂.isLt; nlinarith
            exact hsame (Fin.ext (by omega)) }
  · -- Soundness: reconstruct an accepting `2 ^ m - 1`-step `ComputationPath` from a valid witness!
    rintro ⟨w, hv⟩
    have hsort_eq : ∀ j : Fin k,
        w.sortLayer j (Fin.last _) = flatBitonicSort tapeRecKey (w.sortLayer j 0) := by
      intro j
      have hrec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ (bitonicLayers m).length),
          w.sortLayer j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ =
            flatBitonicRun tapeRecKey ((bitonicLayers m).take ℓ) true (w.sortLayer j 0) := by
        intro ℓ
        induction ℓ with
        | zero => intro _; rfl
        | succ ℓ ih =>
          intro hℓ
          have hstep := hv.layer_step j ⟨ℓ, hℓ⟩
          change w.sortLayer j (⟨ℓ, hℓ⟩ : Fin _).succ = _
          rw [hstep]
          have hcs : (⟨ℓ, hℓ⟩ : Fin (bitonicLayers m).length).castSucc =
              ⟨ℓ, Nat.lt_succ_of_le (Nat.le_of_succ_le hℓ)⟩ := rfl
          rw [hcs, ih (Nat.le_of_succ_le hℓ), List.take_succ_eq_append_getElem hℓ,
            flatBitonicRun_append]
          rfl
      have hfin : Fin.last (bitonicLayers m).length =
          ⟨(bitonicLayers m).length, Nat.lt_succ_self _⟩ := rfl
      rw [hfin, hrec (bitonicLayers m).length le_rfl, flatBitonicSort, List.take_length]
    -- Therefore layer `L` is a strictly sorted permutation of `w.sortLayer j 0`
    have hsorted_spec : ∀ j : Fin k,
        (∀ u, ∃ t, w.sortLayer j (Fin.last _) u = w.sortLayer j 0 t) ∧
        (∀ t, ∃ u, w.sortLayer j (Fin.last _) u = w.sortLayer j 0 t) ∧
        StrictMono (tapeRecKey ∘ w.sortLayer j (Fin.last _)) := by
      intro j
      have hperm : (List.ofFn (w.sortLayer j (Fin.last _))).Perm (List.ofFn (w.sortLayer j 0)) := by
        rw [hsort_eq j]; exact flatBitonicSort_perm tapeRecKey (w.sortLayer j 0)
      have hmono : Monotone (tapeRecKey ∘ w.sortLayer j (Fin.last _)) := by
        rw [hsort_eq j]; exact monotone_flatBitonicSort tapeRecKey (w.sortLayer j 0)
      have hsurj1 : ∀ u, ∃ t, w.sortLayer j (Fin.last _) u = w.sortLayer j 0 t := fun u => by
        obtain ⟨t, ht⟩ := List.mem_ofFn.1 (hperm.subset (List.mem_ofFn.2 ⟨u, rfl⟩))
        exact ⟨t, ht.symm⟩
      have hsurj2 : ∀ t, ∃ u, w.sortLayer j (Fin.last _) u = w.sortLayer j 0 t := fun t =>
        List.mem_ofFn.1 (hperm.symm.subset (List.mem_ofFn.2 ⟨t, rfl⟩))
      have hnodup0 : (List.ofFn (w.sortLayer j 0)).Nodup := by
        rw [List.nodup_ofFn]
        intro a b hab
        rw [hv.layer0 j a, hv.layer0 j b] at hab
        exact congrArg TapeRec.time hab
      have hinj : Function.Injective (w.sortLayer j (Fin.last _)) :=
        List.nodup_ofFn.1 (hperm.nodup_iff.2 hnodup0)
      have hkey_inj : Function.Injective (tapeRecKey ∘ w.sortLayer j (Fin.last _)) := by
        intro u v huv
        obtain ⟨tu, htu⟩ := hsurj1 u
        obtain ⟨tv, htv⟩ := hsurj1 v
        have hkey : (w.workPos j tu).val * 2 ^ m + tu.val =
            (w.workPos j tv).val * 2 ^ m + tv.val := by
          simpa only [Function.comp_apply, htu, htv, hv.layer0, tapeRecKey] using huv
        have htuv : tu = tv := by
          apply Fin.ext
          have hmod := congrArg (· % 2 ^ m) hkey
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt tu.isLt,
            Nat.mod_eq_of_lt tv.isLt] at hmod
          exact hmod
        exact hinj (htu.trans ((congrArg (w.sortLayer j 0) htuv).trans htv.symm))
      exact ⟨hsurj1, hsurj2, hmono.strictMono_of_injective hkey_inj⟩
    -- Sorted adjacent-memory invariant: at every step `t`, `(w.trans t).workSyms j` equals the last
    -- symbol written to cell `w.workPos j t` before `t` (or `none` if never visited before `t`).
    have hread_wk_at : ∀ (t : ℕ) (ht : t < 2 ^ m) (j : Fin k),
        (w.trans ⟨t, ht⟩).workSyms j =
          if hex : ∃ t' : Fin (2 ^ m), t'.val < t ∧
              ((w.workPos j t').val : ℤ) = ((w.workPos j ⟨t, ht⟩).val : ℤ) then
            (w.trans (Finset.max' (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t ∧ ((w.workPos j t').val : ℤ) = ((w.workPos j ⟨t, ht⟩).val : ℤ))
              (by
                obtain ⟨t', ht'⟩ := hex
                exact ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩⟩))).writtenSym j
          else none := by
      intro t ht j
      obtain ⟨hsurj1, hsurj2, hstrict⟩ := hsorted_spec j
      obtain ⟨u, hu⟩ := hsurj2 ⟨t, ht⟩
      cases hu_val : u.val with
      | zero =>
        have hu0 : u = ⟨0, h2m_pos⟩ := Fin.ext hu_val
        have h1 := hv.sorted_first j
        rw [← hu0, hu, hv.layer0 j ⟨t, ht⟩] at h1
        dsimp only at h1
        rw [h1]
        symm
        refine dite_eq_right ?_
        rintro ⟨t', ht'_lt, ht'_pos⟩
        obtain ⟨u', hu'⟩ := hsurj2 t'
        have hw_eq : w.workPos j t' = w.workPos j ⟨t, ht⟩ := Fin.ext (by exact_mod_cast ht'_pos)
        have hlt : tapeRecKey (w.sortLayer j (Fin.last _) u') <
            tapeRecKey (w.sortLayer j (Fin.last _) ⟨0, h2m_pos⟩) := by
          rw [hu', ← hu0, hu, hv.layer0, hv.layer0]; dsimp only [tapeRecKey]; rw [hw_eq]; omega
        exact Nat.not_lt_zero u'.val (hstrict.lt_iff_lt.1 hlt)
      | succ u₀ =>
        have hu_eq : u = ⟨u₀ + 1, by omega⟩ := Fin.ext hu_val
        have hadj := hv.sorted_adj j u₀ (by omega)
        rw [← hu_eq, hu, hv.layer0 j ⟨t, ht⟩] at hadj
        obtain ⟨t₁, ht₁⟩ := hsurj1 ⟨u₀, by omega⟩
        rw [ht₁, hv.layer0 j t₁] at hadj
        dsimp only at hadj
        rw [hadj]
        by_cases hsame : w.workPos j ⟨t, ht⟩ = w.workPos j t₁
        · rw [ite_eq_left hsame]
          have ht1_lt : t₁.val < t := by
            have hlt : tapeRecKey (w.sortLayer j (Fin.last _) ⟨u₀, by omega⟩) <
                tapeRecKey (w.sortLayer j (Fin.last _) ⟨u₀ + 1, by omega⟩) :=
              hstrict (Nat.lt_succ_self u₀)
            rw [← hu_eq, ht₁, hu, hv.layer0, hv.layer0] at hlt
            dsimp only [tapeRecKey] at hlt; rw [hsame] at hlt; omega
          have hpos_eq : ((w.workPos j t₁).val : ℤ) = ((w.workPos j ⟨t, ht⟩).val : ℤ) := by
            exact_mod_cast (congrArg Fin.val hsame).symm
          have hex : ∃ t' : Fin (2 ^ m), t'.val < t ∧
              ((w.workPos j t').val : ℤ) = ((w.workPos j ⟨t, ht⟩).val : ℤ) :=
            ⟨t₁, ht1_lt, hpos_eq⟩
          rw [dite_eq_left hex]
          have hne : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t ∧ ((w.workPos j t').val : ℤ) =
                ((w.workPos j ⟨t, ht⟩).val : ℤ)).Nonempty :=
            ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1_lt, hpos_eq⟩⟩
          have hmax : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t ∧ ((w.workPos j t').val : ℤ) =
                ((w.workPos j ⟨t, ht⟩).val : ℤ)).max' hne = t₁ := by
            apply le_antisymm
            · apply Finset.max'_le; intro t' ht'
              obtain ⟨ht'_lt, ht'_pos⟩ := (Finset.mem_filter.1 ht').2
              obtain ⟨u', hu'⟩ := hsurj2 t'
              have hw_eq : w.workPos j t' = w.workPos j ⟨t, ht⟩ :=
                Fin.ext (by exact_mod_cast ht'_pos)
              have hlt2 : tapeRecKey (w.sortLayer j (Fin.last _) u') <
                  tapeRecKey (w.sortLayer j (Fin.last _) u) := by
                rw [hu', hu, hv.layer0, hv.layer0]; dsimp only [tapeRecKey]; rw [hw_eq]; omega
              have hu'_le : u' ≤ ⟨u₀, by omega⟩ :=
                Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 (by have h := hstrict.lt_iff_lt.1 hlt2; omega))
              have hle1 := hstrict.monotone hu'_le
              dsimp only [Function.comp_apply] at hle1
              rw [hu', ht₁, hv.layer0, hv.layer0] at hle1
              dsimp only [tapeRecKey] at hle1
              rw [hw_eq, hsame] at hle1; exact Fin.mk_le_mk.2 (by omega)
            · exact Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1_lt, hpos_eq⟩)
          simp only [hmax]
        · rw [ite_eq_right hsame]
          symm; refine dite_eq_right ?_
          rintro ⟨t', ht'_lt, ht'_pos⟩
          obtain ⟨u', hu'⟩ := hsurj2 t'
          have hw_eq : w.workPos j t' = w.workPos j ⟨t, ht⟩ := Fin.ext (by exact_mod_cast ht'_pos)
          have hlt2 : tapeRecKey (w.sortLayer j (Fin.last _) u') <
              tapeRecKey (w.sortLayer j (Fin.last _) u) := by
            rw [hu', hu, hv.layer0, hv.layer0]; dsimp only [tapeRecKey]; rw [hw_eq]; omega
          have hu'_le : u' ≤ ⟨u₀, by omega⟩ :=
            Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 (by have h := hstrict.lt_iff_lt.1 hlt2; omega))
          have hle1 := hstrict.monotone hu'_le
          have hlt12 : tapeRecKey (w.sortLayer j (Fin.last _) ⟨u₀, by omega⟩) <
              tapeRecKey (w.sortLayer j (Fin.last _) ⟨u₀ + 1, by omega⟩) :=
            hstrict (Nat.lt_succ_self u₀)
          dsimp only [Function.comp_apply] at hle1
          rw [← hu_eq, ht₁, hu, hv.layer0, hv.layer0] at hlt12
          rw [hu', ht₁, hv.layer0, hv.layer0] at hle1
          dsimp only [tapeRecKey] at hle1 hlt12
          rw [hw_eq] at hle1
          have h1 : (w.workPos j ⟨t, ht⟩).val ≤ (w.workPos j t₁).val := by
            have := t₁.isLt; nlinarith
          have h2 : (w.workPos j t₁).val ≤ (w.workPos j ⟨t, ht⟩).val := by
            have := (⟨t, ht⟩ : Fin (2 ^ m)).isLt; nlinarith
          exact hsame (Fin.ext (by omega))
    -- Reconstruct the exact sequence of configurations `cfgRec t` iteratively from `initCfg`
    let stepCfg : (t : ℕ) → (ht : t < 2 ^ m) → Cfg k Bool State x → Cfg k Bool State x :=
      fun t ht c => (w.trans ⟨t, ht⟩).action.apply c
    let cfgAt : (t : ℕ) → (ht : t < 2 ^ m) → Cfg k Bool State x :=
      fun t => Nat.rec (fun _ => ntm.initCfg x)
        (fun t ih ht => stepCfg t (by omega) (ih (by omega))) t
    have hcfgAt0 : ∀ {ht}, cfgAt 0 ht = ntm.initCfg x := fun {_} => rfl
    have hcfgAtS : ∀ t {ht},
        cfgAt (t + 1) ht = (w.trans ⟨t, by omega⟩).action.apply (cfgAt t (by omega)) :=
      fun _ {_} => rfl
    -- Invariants of `cfgAt t`
    have hinv : ∀ (t : ℕ) (ht : t < 2 ^ m),
        (cfgAt t ht).state = (w.trans ⟨t, ht⟩).curState ∧
        outView (cfgAt t ht).output = w.outV ⟨t, ht⟩ ∧
        (cfgAt t ht).inputPos = w.inPos ⟨t, ht⟩ ∧
        (∀ j, (cfgAt t ht).workTapePos j + (2 ^ m : ℤ) = ((w.workPos j ⟨t, ht⟩).val : ℤ)) ∧
        (∀ j z, (cfgAt t ht).workTapes j z =
          if hex : ∃ t' : Fin (2 ^ m), t'.val < t ∧
              ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ) then
            (w.trans (Finset.max' (Finset.univ.filter fun t' : Fin (2 ^ m) =>
              t'.val < t ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ))
              (show (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                t'.val < t ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)).Nonempty from by
                obtain ⟨t', ht'⟩ := hex
                exact ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩⟩))).writtenSym j
          else none) := by
      intro t
      induction t with
      | zero =>
        intro ht
        refine ⟨hv.init_state.symm, hv.init_outV.symm, hv.init_inPos.symm,
          fun j => by
            rw [hcfgAt0]
            simp only [MultiTapeNTM.initCfg, Cfg.init, zero_add]
            exact_mod_cast (hv.init_workPos j).symm,
          fun j z => by
            rw [hcfgAt0]
            simp only [MultiTapeNTM.initCfg, Cfg.init, Nat.not_lt_zero, false_and,
              exists_false, ↓reduceDIte]⟩
      | succ t ih =>
        intro ht
        obtain ⟨hst, houtV, hinP, hwkP, hwkT⟩ := ih (by omega)
        have hread_wk : ∀ j : Fin k,
            (w.trans ⟨t, by omega⟩).workSyms j = (cfgAt t (by omega)).workTapeSymbols j := by
          intro j
          change _ = (cfgAt t (by omega)).workTapes j ((cfgAt t (by omega)).workTapePos j)
          rw [hwkT j ((cfgAt t (by omega)).workTapePos j), hwkP j]
          exact hread_wk_at t (by omega) j
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hcfgAtS t (ht := ht), Action.apply_state]; exact (hv.step_state t ht).symm
        · rw [hcfgAtS t (ht := ht), Action.apply_output, outView_append_toList, houtV,
            ← hv.step_outV t ht]
        · rw [hcfgAtS t (ht := ht), Action.apply_inputPos, hinP, ← hv.step_inPos t ht]
        · intro j
          rw [hcfgAtS t (ht := ht), Action.apply_workTapePos]
          have := hwkP j; have := hv.step_workPos j t ht; linarith
        · intro j z
          rw [hcfgAtS t (ht := ht), Action.apply_workTapes]
          dsimp only
          by_cases hcur : ((w.workPos j ⟨t, by omega⟩).val : ℤ) = z + (2 ^ m : ℤ)
          · have hpos_z : (cfgAt t (by omega)).workTapePos j = z := by have := hwkP j; linarith
            have hex : ∃ t' : Fin (2 ^ m), t'.val < t + 1 ∧
                ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ) :=
              ⟨⟨t, by omega⟩, Nat.lt_succ_self t, hcur⟩
            rw [dite_eq_left hex]
            have hne : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                t'.val < t + 1 ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)).Nonempty :=
              ⟨⟨t, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self t, hcur⟩⟩
            have hmax : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                t'.val < t + 1 ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)).max' hne =
                ⟨t, by omega⟩ := by
              apply le_antisymm
              · apply Finset.max'_le; intro y hy
                exact Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 (Finset.mem_filter.1 hy).2.1)
              · exact Finset.le_max' _ _
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_self t, hcur⟩)
            simp only [hmax, ValidTrans.writtenSym]
            cases hw : ((w.trans ⟨t, by omega⟩).action.workTapes j).1 with
            | none =>
              simp only [Option.getD_none, ← hpos_z]
              exact (hread_wk j).symm
            | some s =>
              dsimp only
              rw [Option.getD_some, hpos_z, Function.update_self]
          · have hpos_ne : z ≠ (cfgAt t (by omega)).workTapePos j := by
              have := hwkP j; intro h; exact hcur (by linarith)
            have hfilt : (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                t'.val < t + 1 ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)) =
                (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                  t'.val < t ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hp⟩
                have hne : y.val ≠ t := fun h => hcur (by
                  have : y = ⟨t, by omega⟩ := Fin.ext h; rwa [← this])
                exact ⟨by omega, hp⟩
              · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
            have hex_iff : (∃ t' : Fin (2 ^ m), t'.val < t + 1 ∧
                ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)) ↔
                (∃ t' : Fin (2 ^ m), t'.val < t ∧
                  ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)) := by
              constructor
              · rintro ⟨y, hlt, hp⟩
                have hm' : y ∈ Finset.univ.filter (fun t' : Fin (2 ^ m) =>
                    t'.val < t ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)) := by
                  rw [← hfilt]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hp⟩
                exact ⟨y, (Finset.mem_filter.1 hm').2⟩
              · rintro ⟨y, hlt, hp⟩; exact ⟨y, by omega, hp⟩
            have hrhs : (cfgAt t (by omega)).workTapes j z =
                if hex : ∃ t' : Fin (2 ^ m), t'.val < t + 1 ∧
                    ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ) then
                  (w.trans (Finset.max' (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                    t'.val < t + 1 ∧ ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ))
                    (show (Finset.univ.filter fun t' : Fin (2 ^ m) =>
                      t'.val < t + 1 ∧ ((w.workPos j t').val : ℤ) =
                        z + (2 ^ m : ℤ)).Nonempty from by
                      obtain ⟨t', ht'⟩ := hex
                      exact ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩⟩))).writtenSym j
                else none := by
              rw [hwkT j z]
              by_cases hex : ∃ t' : Fin (2 ^ m), t'.val < t ∧
                  ((w.workPos j t').val : ℤ) = z + (2 ^ m : ℤ)
              · rw [dite_eq_left hex, dite_eq_left (hex_iff.2 hex)]
                congr 2; simp only [hfilt]
              · rw [dite_eq_right hex, dite_eq_right (mt hex_iff.1 hex)]
            cases ((w.trans ⟨t, by omega⟩).action.workTapes j).1 with
            | none => exact hrhs
            | some s =>
              dsimp only
              rw [Function.update_of_ne hpos_ne]
              exact hrhs
    -- Assemble the `ComputationPath` of length `2 ^ m - 1`
    have hstep_rel : ∀ t : Fin (2 ^ m - 1),
        ntm.Step (cfgAt t.val (by omega)) (cfgAt (t.val + 1) (by omega)) := by
      intro t
      obtain ⟨hst, _, hinP, hwkP, hwkT⟩ := hinv t.val (by omega)
      -- Re-derive `workSyms = workTapeSymbols` at step `t` (same proof via `hinv (t + 1)`?
      -- Even cleaner: check `curState` cases!)
      have hread_in : (w.trans ⟨t.val, by omega⟩).inSym = (cfgAt t.val (by omega)).inputSymbol := by
        rw [hv.in_read, ← hinP, inputSymAt_eq_cfg_inputSymbol]
      -- Note: prove `hread_wk` from `hinv` directly (reuse the 1-line lemma below!)
      rcases hq : (w.trans ⟨t.val, by omega⟩).curState with _ | q
      · have hval := (w.trans ⟨t.val, by omega⟩).valid
        rw [hq] at hval
        obtain ⟨has, hai, hao, haw⟩ := hval
        rw [step_of_halt (hst.trans hq), hcfgAtS t.val (ht := by omega)]
        apply Cfg.ext
        · simp only [Action.apply_state, has, hst, hq]
        · simp only [Action.apply_inputPos, hai, moveInputPos_zero]
        · funext j z; simp only [Action.apply_workTapes, haw]
        · funext j; simp only [Action.apply_workTapePos, haw, SignType.coe_zero, add_zero]
        · simp only [Action.apply_output, hao, Option.toList_none, List.append_nil]
      · -- Running step: need `(w.trans t).workSyms = (cfgAt t).workTapeSymbols`
        have hwk_eq : (w.trans ⟨t.val, by omega⟩).workSyms =
            (cfgAt t.val (by omega)).workTapeSymbols := by
          funext j
          change _ = (cfgAt t.val (by omega)).workTapes j ((cfgAt t.val (by omega)).workTapePos j)
          rw [hwkT j ((cfgAt t.val (by omega)).workTapePos j), hwkP j]
          exact hread_wk_at t.val (by omega) j
        have hTr := (w.trans ⟨t.val, by omega⟩).valid
        rw [hq] at hTr
        simp only [MultiTapeNTM.Step, hst, hq]
        exact ⟨(w.trans ⟨t.val, by omega⟩).action, by rwa [← hread_in, ← hwk_eq], rfl⟩
    let p : ntm.ComputationPath x :=
      { length := 2 ^ m - 1
        toFun := fun i => cfgAt i.val (by omega)
        step := fun t => hstep_rel t
        head_eq := rfl }
    obtain ⟨hst_last, hout_last, -, -, -⟩ := hinv (2 ^ m - 1) (Nat.sub_lt h2m_pos Nat.one_pos)
    refine ⟨p, rfl, ?_, ?_⟩
    · change (p.toFun (Fin.last (2 ^ m - 1))).state = none
      simp only [p, Fin.val_last]
      rw [hst_last, hv.accept_state]
    · rw [← outView_eq_one_iff]
      change outView (p.toFun (Fin.last (2 ^ m - 1))).output = 1
      simp only [p, Fin.val_last]
      rw [hout_last, hv.accept_outV]

end Cslib.Circuits.Boolean.Tableau
