/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered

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
    have hmul : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by
      rw [Nat.mul_add, Nat.mul_comm (d + 1) d, Nat.mul_comm (d + 1) 2]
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
  have hstep : (bitonicLayers (d + 1)).length = d * (d + 1) / 2 + (d + 1) := by
    simp only [bitonicLayers, List.length_append, List.length_map, List.length_range,
      length_bitonicLayers]
  have hmono : (bitonicLayers (d + 1)).length ≤ (bitonicLayers m).length := by
    rw [length_bitonicLayers, length_bitonicLayers]
    exact Nat.div_le_div_right (Nat.mul_le_mul hd (by omega))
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
    · simp only [bitonicLayers, List.length_append, List.length_map, List.length_range] at hℓ
      rw [length_bitonicLayers] at hℓ hk
      let s := ℓ - k * (k + 1) / 2
      exact ⟨k, k - s, Nat.lt_succ_self k, Nat.sub_le k s, by dsimp only [s]; omega⟩

/-- Partner index of `i < 2 ^ m` at bit position `h < m`: flips bit `h` (adding `2 ^ h` if bit `h`
is `0`, subtracting `2 ^ h` if bit `h` is `1`). -/
@[expose] def bitonicPartner (h i : ℕ) : ℕ :=
  if (i / 2 ^ h) % 2 = 0 then i + 2 ^ h else i - 2 ^ h

private theorem bitonicPartner_eq_partner (h i : ℕ) : bitonicPartner h i = partner h i := by
  dsimp only [bitonicPartner, partner]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs <;> simp_all

theorem bitonicPartner_lt {m h i : ℕ} (hh : h < m) (hi : i < 2 ^ m) :
    bitonicPartner h i < 2 ^ m :=
  bitonicPartner_eq_partner h i ▸ partner_lt hh hi

theorem bitonicPartner_eq_xor (h i : ℕ) : bitonicPartner h i = i ^^^ 2 ^ h := by
  have hadd : ∀ j : ℕ, j.testBit h = false → j + 2 ^ h = j ^^^ 2 ^ h := by
    intro j hj
    have hdm := Nat.div_add_mod j (2 ^ h)
    have hR := Nat.mod_lt j (Nat.two_pow_pos h)
    have hq_even : j / 2 ^ h % 2 = 0 := by
      have := Nat.testBit_eq_decide_div_mod_eq (x := j) (i := h)
      rw [this] at hj; simp only [decide_eq_false_iff_not] at hj; omega
    obtain ⟨q, hq⟩ : ∃ q, j / 2 ^ h = 2 * q := ⟨j / 2 ^ h / 2, by omega⟩
    generalize j % 2 ^ h = r at hdm hR
    have hj_eq : j = 2 ^ h * (2 * q) + r := by rw [← hq, hdm]
    have hj_add : j + 2 ^ h = 2 ^ h * (2 * q + 1) + r := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, ← hj_eq]
    apply Nat.eq_of_testBit_eq; intro b
    rw [hj_add, Nat.testBit_xor, Nat.testBit_two_pow, hj_eq,
      Nat.testBit_two_pow_mul_add _ hR, Nat.testBit_two_pow_mul_add _ hR]
    by_cases hbh : b < h
    · simp only [hbh, ↓reduceIte, show h ≠ b by omega, decide_false, Bool.xor_false]
    · simp only [hbh, ↓reduceIte]
      rcases eq_or_ne b h with rfl | hne
      · simp only [Nat.sub_self, Nat.testBit_zero, decide_true, Bool.xor_true]
        have : (2 * q + 1) % 2 = 1 := by omega
        have : (2 * q) % 2 = 0 := by omega
        simp_all
      · obtain ⟨k, hk⟩ : ∃ k, b - h = k + 1 := ⟨b - h - 1, by omega⟩
        rw [hk, Nat.testBit_succ, Nat.testBit_succ, decide_eq_false (Ne.symm hne), Bool.xor_false]
        congr 1; omega
  rw [bitonicPartner_eq_partner, partner]
  cases hb : i.testBit h
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hadd i hb
  · simp only [↓reduceIte]
    have hjb : (i ^^^ 2 ^ h).testBit h = false := by
      rw [Nat.testBit_xor, hb, Nat.testBit_two_pow_self]; rfl
    have heq : (i ^^^ 2 ^ h) + 2 ^ h = i := by
      rw [hadd _ hjb, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega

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

/-- Pointwise agreement between `flatBitonicRun` on `bitonicLayers m` and `Cslib.BitonicSort.sort`,
proved by bridging each flat layer directly to `Cslib.BitonicSort.cmpRun_schedule`. -/
private theorem flatBitonicRun_eq_sort {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {m : ℕ} (asc : Bool) (arr : Fin (2 ^ m) → α) (i : Fin (2 ^ m)) :
    flatBitonicRun key (bitonicLayers m) asc arr i =
      BitonicSort.sort key m asc (arr ∘ finArityEquiv m) ((finArityEquiv m).symm i) := by
  have hsch : ∀ n, schedule n = (bitonicLayers n).map fun p => (p.1 + 1, p.2) := fun n => by
    induction n with
    | zero => rfl
    | succ d ih =>
      rw [schedule_succ, mergeLayers, bitonicLayers, List.map_append, ← ih]
      refine congrArg _ (List.ext_getElem (by simp) fun k h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      rfl
  have hlayer : ∀ {stage h : ℕ} (hh : h ≤ stage) (hs : stage < m)
      (cur : Fin (2 ^ m) → α) (A : ℕ → α) (hA : ∀ j : Fin (2 ^ m), A j.val = cur j)
      (j : Fin (2 ^ m)),
      flatBitonicLayer key stage h asc cur j =
        swapLayer h (cmpFlag key (dirFn m asc) (stage + 1) h A) A j.val := by
    intro stage h hh hs cur A hA j
    have hhm : h < m := Nat.lt_of_le_of_lt hh hs
    have htb : ∀ k w : ℕ, (w / 2 ^ k % 2 = 0) ↔ w.testBit k = false := fun k w => by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false_iff_not]; omega
    have hlow_tb : (low h j.val).testBit (stage + 1) = j.val.testBit (stage + 1) := by
      dsimp only [low]
      split_ifs with hb
      · have hsub : j.val - 2 ^ h = j.val ^^^ 2 ^ h := by
          rw [← bitonicPartner_eq_xor, bitonicPartner_eq_partner, partner, ite_eq_left hb]
        rw [hsub, Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.xor_false]
      · rfl
    have hdir :
        (if stage + 1 = m then asc else decide (j.val / 2 ^ (stage + 1) % 2 = 0)) =
          dirFn m asc (stage + 1) (low h j.val) := by
      dsimp only [dirFn]
      by_cases hm : stage + 1 = m
      · simp [hm]
      · rw [ite_eq_right hm, ite_eq_right (by omega), hlow_tb, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.not_eq_true', htb]
    have hAp : A (partner h j.val) =
        cur ⟨bitonicPartner h j.val, bitonicPartner_lt hhm j.isLt⟩ := by
      rw [hA ⟨partner h j.val, partner_lt hhm j.isLt⟩]
      exact congrArg cur (Fin.ext (bitonicPartner_eq_partner h j.val).symm)
    dsimp only [flatBitonicLayer, swapLayer, swapSource, cmpFlag]
    rw [dite_eq_left hhm, hdir]
    by_cases h0 : j.val / 2 ^ h % 2 = 0
    · have hb : j.val.testBit h = false := (htb h j.val).1 h0
      have hlow : low h j.val = j.val := by simp [low, hb]
      have hpart : j.val + 2 ^ h = partner h j.val := by simp [partner, hb]
      simp only [h0, ↓reduceIte, hlow, hpart]
      cases dirFn m asc (stage + 1) j.val <;>
        by_cases hcmp : key (cur ⟨bitonicPartner h j.val, bitonicPartner_lt hhm j.isLt⟩) <
          key (cur j) <;>
        simp [hcmp, hAp, hA j]
    · have hb : j.val.testBit h = true := Bool.eq_true_of_not_eq_false (mt (htb h j.val).2 h0)
      have hlow : low h j.val = partner h j.val := by simp [low, partner, hb]
      have hhi : partner h j.val + 2 ^ h = j.val := by
        simp [partner, hb, Nat.sub_add_cancel (Nat.ge_two_pow_of_testBit hb)]
      simp only [h0, ↓reduceIte, hlow, hhi]
      cases dirFn m asc (stage + 1) (partner h j.val) <;>
        by_cases hcmp : key (cur j) <
          key (cur ⟨bitonicPartner h j.val, bitonicPartner_lt hhm j.isLt⟩) <;>
        simp [hcmp, hAp, hA j]
  have hrun : ∀ (ls : List (ℕ × ℕ)) (_ : ∀ p ∈ ls, p.2 ≤ p.1 ∧ p.1 < m)
      (cur : Fin (2 ^ m) → α) (A : ℕ → α) (_ : ∀ j : Fin (2 ^ m), A j.val = cur j)
      (j : Fin (2 ^ m)),
      flatBitonicRun key ls asc cur j =
        cmpRun key (dirFn m asc) (ls.map fun p => (p.1 + 1, p.2)) A j.val := by
    intro ls
    induction ls with
    | nil => intro _ _ _ hA j; exact (hA j).symm
    | cons p tl ih =>
      intro hls cur A hA j
      obtain ⟨hp_le, hp_lt⟩ := hls p List.mem_cons_self
      rw [flatBitonicRun, List.foldl_cons, List.map_cons, cmpRun]
      exact ih (fun q hq => hls q (List.mem_cons_of_mem _ hq)) _ _
        (fun k => (hlayer hp_le hp_lt cur A hA k).symm) j
  let A : ℕ → α := fun w => if h : w < 2 ^ m then arr ⟨w, h⟩ else arr ⟨0, Nat.two_pow_pos m⟩
  have hcomp : A ∘ (Fin.val : Fin (arity m) → ℕ) = arr ∘ finArityEquiv m := funext fun u => by
    have hu : u.val < 2 ^ m := arity_eq_two_pow m ▸ u.isLt
    simp only [Function.comp_apply, A, dite_eq_left hu, finArityEquiv, finCongr_apply]; rfl
  rw [hrun _ (fun _ hp => mem_bitonicLayers_bounds hp) arr A (fun j => dite_eq_left j.isLt) i,
    ← hsch m]
  have hcmp := congrFun (cmpRun_schedule key m asc A) ((finArityEquiv m).symm i)
  rw [hcomp] at hcmp
  simpa only [Function.comp_apply, finArityEquiv, finCongr_symm, finCongr_apply, Fin.val_cast]
    using hcmp

private theorem perm_ofFn_cast {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin n₂ → α) :
    (List.ofFn (f ∘ Fin.cast h)).Perm (List.ofFn f) := by
  subst h; exact List.Perm.refl _

/-- `flatBitonicSort` preserves the multiset of complete records. -/
theorem flatBitonicSort_perm {α κ : Type*} [LinearOrder κ] (key : α → κ) {m : ℕ}
    (arr : Fin (2 ^ m) → α) :
    (List.ofFn (flatBitonicSort key arr)).Perm (List.ofFn arr) := by
  have heq : flatBitonicSort key arr =
      BitonicSort.sort key m true (arr ∘ finArityEquiv m) ∘ (finArityEquiv m).symm :=
    funext fun i => flatBitonicRun_eq_sort key true arr i
  rw [heq]
  exact ((perm_ofFn_cast (arity_eq_two_pow m).symm _).trans
    (BitonicSort.sort_perm key m true (arr ∘ finArityEquiv m))).trans
    (perm_ofFn_cast (arity_eq_two_pow m) _)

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
  dsimp only [inputSymAt]
  split_ifs with h1 h2
  · exact (inputSymbol_eq_none_of_boundary (.inl h1)).symm
  · exact (inputSymbolInner (cfg.inputPos.val - 1) (by omega) (by omega)).symm
  · exact (inputSymbol_eq_none_of_boundary (.inr (by have := cfg.inputPos.isLt; omega))).symm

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

/-! ### Bidirectional Memory-Consistency Characterization -/

/-- Symbol last written to cell `z` strictly before step `t`, or `none` if never visited before
step `t`. -/
private def lastWriteAt {α β : Type*} [DecidableEq α] {N : ℕ}
    (pos : Fin N → α) (written : Fin N → Option β) (z : α) : (t : ℕ) → t ≤ N → Option β
  | 0, _ => none
  | t + 1, ht =>
    if pos ⟨t, ht⟩ = z then written ⟨t, ht⟩
    else lastWriteAt pos written z t (Nat.le_of_succ_le ht)

private theorem lastWriteAt_eq_none {α β : Type*} [DecidableEq α] {N : ℕ}
    {pos : Fin N → α} {written : Fin N → Option β} {z : α} {t : ℕ} (ht : t ≤ N)
    (h : ∀ s : Fin N, s.val < t → pos s ≠ z) :
    lastWriteAt pos written z t ht = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastWriteAt, ite_eq_right (h ⟨t, ht⟩ (Nat.lt_succ_self t))]
    exact ih (Nat.le_of_succ_le ht) fun s hs => h s (Nat.lt_succ_of_lt hs)

private theorem lastWriteAt_eq_of_last {α β : Type*} [DecidableEq α] {N : ℕ}
    {pos : Fin N → α} {written : Fin N → Option β} {z : α} {t : ℕ} (ht : t ≤ N)
    {t₁ : Fin N} (ht₁ : t₁.val < t) (hpos : pos t₁ = z)
    (hgap : ∀ s : Fin N, t₁.val < s.val → s.val < t → pos s ≠ z) :
    lastWriteAt pos written z t ht = written t₁ := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [lastWriteAt]
    by_cases heq : t₁.val = t
    · have hfin : (⟨t, ht⟩ : Fin N) = t₁ := Fin.ext heq.symm
      rw [hfin, ite_eq_left hpos]
    · have hlt : t₁.val < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 ht₁) heq
      rw [ite_eq_right (hgap ⟨t, ht⟩ hlt (Nat.lt_succ_self t))]
      exact ih (Nat.le_of_succ_le ht) hlt fun s h1 h2 => hgap s h1 (Nat.lt_succ_of_lt h2)

private theorem lastWriteAt_congr_pos {α₁ α₂ β : Type*} [DecidableEq α₁] [DecidableEq α₂]
    {N : ℕ} {pos₁ : Fin N → α₁} {pos₂ : Fin N → α₂} {written : Fin N → Option β}
    {z₁ : α₁} {z₂ : α₂} {t : ℕ} (ht : t ≤ N)
    (hiff : ∀ s : Fin N, s.val < t → (pos₁ s = z₁ ↔ pos₂ s = z₂)) :
    lastWriteAt pos₁ written z₁ t ht = lastWriteAt pos₂ written z₂ t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [lastWriteAt, hiff ⟨t, ht⟩ (Nat.lt_succ_self t)]
    split_ifs
    · rfl
    · exact ih (Nat.le_of_succ_le ht) fun s hs => hiff s (Nat.lt_succ_of_lt hs)

private theorem tapeRecKey_lt_iff {m : ℕ} (r₁ r₂ : TapeRec m) :
    tapeRecKey r₁ < tapeRecKey r₂ ↔
      r₁.pos < r₂.pos ∨ (r₁.pos = r₂.pos ∧ r₁.time < r₂.time) := by
  dsimp only [tapeRecKey]
  have h1 := r₁.time.isLt; have h2 := r₂.time.isLt
  constructor
  · intro h
    rcases lt_trichotomy r₁.pos r₂.pos with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Fin.lt_def.2 (by rw [heq] at h; omega)⟩
    · have : (r₂.pos.val + 1) * 2 ^ m ≤ r₁.pos.val * 2 ^ m := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  · rintro (hlt | ⟨heq, hlt⟩)
    · have : (r₁.pos.val + 1) * 2 ^ m ≤ r₂.pos.val * 2 ^ m := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · rw [heq]; exact Nat.add_lt_add_left hlt _

private theorem apply_workTapes_eq_ite {k : ℕ} {State : Type*} {ntm : MultiTapeNTM k Bool State}
    {x : List Bool} (tr : ValidTrans ntm) (cfg : Cfg k Bool State x) (j : Fin k) (z : ℤ)
    (hwk : tr.workSyms j = cfg.workTapeSymbols j) :
    (tr.action.apply cfg).workTapes j z =
      if cfg.workTapePos j = z then tr.writtenSym j else cfg.workTapes j z := by
  rw [Action.apply_workTapes]
  dsimp only [ValidTrans.writtenSym]
  cases (tr.action.workTapes j).1 with
  | none =>
    simp only [Option.getD_none, hwk]
    split_ifs with h
    · rw [← h]; rfl
    · rfl
  | some s =>
    simp only [Option.getD_some]
    split_ifs with h
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne (Ne.symm h)]

private theorem ValidTrans.apply_of_halted {k : ℕ} {State : Type*}
    {ntm : MultiTapeNTM k Bool State} {x : List Bool} (tr : ValidTrans ntm)
    (c : Cfg k Bool State x) (htr : tr.curState = none) (hc : c.state = none) :
    tr.action.apply c = c := by
  have hval := tr.valid; rw [htr] at hval
  obtain ⟨has, hai, hao, haw⟩ := hval
  apply Cfg.ext
  · simp only [Action.apply_state, has, hc]
  · simp only [Action.apply_inputPos, hai, moveInputPos_zero]
  · funext j z; simp only [Action.apply_workTapes, haw]
  · funext j; simp only [Action.apply_workTapePos, haw, SignType.coe_zero, add_zero]
  · simp only [Action.apply_output, hao, Option.toList_none, List.append_nil]

/-- The local first/adjacent memory checks on `flatBitonicSort tapeRecKey init` hold if and only
if every record's `readSym` equals the last `writtenSym` at the same position before its step. -/
private theorem sorted_mem_checks_iff {m : ℕ} (init : Fin (2 ^ m) → TapeRec m)
    (htime : ∀ t, (init t).time = t) :
    let sorted := flatBitonicSort tapeRecKey init
    ((sorted ⟨0, Nat.two_pow_pos m⟩).readSym = none ∧
     ∀ (u : ℕ) (hu : u + 1 < 2 ^ m),
       let prev := sorted ⟨u, by omega⟩
       let curr := sorted ⟨u + 1, hu⟩
       curr.readSym = if curr.pos = prev.pos then prev.writtenSym else none) ↔
    ∀ t : Fin (2 ^ m),
      (init t).readSym =
        lastWriteAt (fun s => (init s).pos) (fun s => (init s).writtenSym)
          (init t).pos t.val t.isLt.le := by
  intro sorted
  have hperm : (List.ofFn sorted).Perm (List.ofFn init) := flatBitonicSort_perm tapeRecKey init
  have hsorted_eq : ∀ u, sorted u = init (sorted u).time := fun u => by
    obtain ⟨t, ht⟩ := List.mem_ofFn.1 (hperm.subset (List.mem_ofFn.2 ⟨u, rfl⟩))
    rw [← ht, htime]
  have hsurj : Function.Surjective (fun u => (sorted u).time) := fun t => by
    obtain ⟨u, hu⟩ := List.mem_ofFn.1 (hperm.symm.subset (List.mem_ofFn.2 ⟨t, rfl⟩))
    exact ⟨u, by dsimp only; rw [hu, htime]⟩
  let e : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
    Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have he_eq : ∀ u, sorted u = init (e u) := hsorted_eq
  have hstrict : StrictMono (fun u => tapeRecKey (init (e u))) := by
    have hmono : Monotone (fun u => tapeRecKey (init (e u))) := fun u v huv => by
      dsimp only
      rw [← he_eq u, ← he_eq v]
      exact monotone_flatBitonicSort tapeRecKey init huv
    refine hmono.strictMono_of_injective fun u v huv => e.injective (Fin.ext ?_)
    have hmod := congrArg (· % 2 ^ m) huv
    simpa only [tapeRecKey, htime, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (e u).isLt, Nat.mod_eq_of_lt (e v).isLt] using hmod
  have hkey_lt : ∀ {a b : Fin (2 ^ m)},
      (init a).pos = (init b).pos → a.val < b.val → (e.symm a).val < (e.symm b).val :=
    fun hpos hlt => hstrict.lt_iff_lt.1 (by
      rw [e.apply_symm_apply, e.apply_symm_apply, tapeRecKey_lt_iff]
      exact Or.inr ⟨hpos, by rw [htime, htime]; exact hlt⟩)
  have hexp0 :
      lastWriteAt (fun s => (init s).pos) (fun s => (init s).writtenSym)
        (init (e ⟨0, Nat.two_pow_pos m⟩)).pos (e ⟨0, Nat.two_pow_pos m⟩).val
        (e ⟨0, Nat.two_pow_pos m⟩).isLt.le = none :=
    lastWriteAt_eq_none _ fun s hs hpos =>
      Nat.not_lt_zero _ (by simpa only [e.symm_apply_apply] using hkey_lt hpos hs)
  have hexp_succ : ∀ (u : ℕ) (hu : u + 1 < 2 ^ m),
      let t₁ := e ⟨u, by omega⟩
      let t₂ := e ⟨u + 1, hu⟩
      lastWriteAt (fun s => (init s).pos) (fun s => (init s).writtenSym)
        (init t₂).pos t₂.val t₂.isLt.le =
        if (init t₂).pos = (init t₁).pos then (init t₁).writtenSym else none := by
    intro u hu t₁ t₂
    have hlt12 := (tapeRecKey_lt_iff _ _).1
      (hstrict (show (⟨u, by omega⟩ : Fin _) < ⟨u + 1, hu⟩ from Nat.lt_succ_self u))
    by_cases hsame : (init t₂).pos = (init t₁).pos
    · rw [ite_eq_left hsame]
      have ht1_lt : t₁.val < t₂.val := by
        rcases hlt12 with hlt | ⟨_, hlt⟩
        · exact absurd hsame.symm (ne_of_lt hlt)
        · rwa [htime, htime] at hlt
      refine lastWriteAt_eq_of_last _ ht1_lt hsame.symm fun s h1 h2 hpos => ?_
      have hu1 : u < (e.symm s).val := by
        simpa only [t₁, e.symm_apply_apply] using hkey_lt (hsame.symm.trans hpos.symm) h1
      have hu2 : (e.symm s).val < u + 1 := by
        simpa only [t₂, e.symm_apply_apply] using hkey_lt hpos h2
      omega
    · rw [ite_eq_right hsame]
      refine lastWriteAt_eq_none _ fun s hs hpos => ?_
      have hu_lt : (e.symm s).val < u + 1 := by
        simpa only [t₂, e.symm_apply_apply] using hkey_lt hpos hs
      have hu_le : e.symm s ≤ ⟨u, by omega⟩ := Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 hu_lt)
      have hle1 : ¬ tapeRecKey (init t₁) < tapeRecKey (init s) := by
        simpa only [e.apply_symm_apply] using not_lt.2 (hstrict.monotone hu_le)
      rw [tapeRecKey_lt_iff] at hle1
      rcases hlt12 with hlt | ⟨heq, _⟩
      · exact hle1 (Or.inl (hpos ▸ hlt))
      · exact hsame heq.symm
  rw [← e.forall_congr_right]
  constructor
  · rintro ⟨h0, hadj⟩ ⟨u, hu⟩
    cases u with
    | zero => simpa only [he_eq, hexp0] using h0
    | succ u => simpa only [he_eq, hexp_succ u hu] using hadj u hu
  · intro hall
    refine ⟨?_, fun u hu => ?_⟩
    · simpa only [he_eq, hexp0] using hall ⟨0, Nat.two_pow_pos m⟩
    · simpa only [he_eq, hexp_succ u hu] using hall ⟨u + 1, hu⟩

/-- **Main Combinatorial Equivalence (Bitonic-Sort Memory Verification):**
For any `k`-work-tape `MultiTapeNTM`, input `x`, and `m ≥ 1`, an accepting `2 ^ m - 1`-step
computation path exists if and only if there exists a valid `BitonicTraceWitness`. -/
theorem acceptsAtTime_iff_exists_bitonicTraceWitness {k : ℕ} {State : Type*}
    (ntm : MultiTapeNTM k Bool State) (x : List Bool) {m : ℕ} (hm : 1 ≤ m) :
    (∃ p : ntm.ComputationPath x, p.time = 2 ^ m - 1 ∧ p.last.Halted ∧ p.last.output = [true]) ↔
      ∃ w : BitonicTraceWitness ntm x m, w.Valid hm := by
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  constructor
  · -- Completeness: extract a valid `BitonicTraceWitness` from an accepting `ComputationPath`
    rintro ⟨p, htime, hhalt, hout⟩
    have hlen : p.length = 2 ^ m - 1 := htime
    let hcfg : Fin (2 ^ m) → Cfg k Bool State x := fun t => p.toFun ⟨t.val, by omega⟩
    have hcfg0 : hcfg ⟨0, h2m_pos⟩ = ntm.initCfg x := by
      have h0 : (⟨0, by omega⟩ : Fin (p.length + 1)) = 0 := Fin.ext rfl
      dsimp only [hcfg]; rw [h0]; exact p.head_eq
    have hcfglast : hcfg ⟨2 ^ m - 1, Nat.sub_lt h2m_pos Nat.one_pos⟩ = p.last := by
      dsimp only [hcfg, RelSeries.last]; congr 1; exact Fin.ext (by simp only [Fin.val_last]; omega)
    have hpos_bd : ∀ (j : Fin k) (t : Fin (2 ^ m)), |(hcfg t).workTapePos j| ≤ t.val := by
      intro j ⟨t, ht⟩
      induction t with
      | zero =>
        rw [hcfg0]; simp only [MultiTapeNTM.initCfg, Cfg.init, abs_zero, Nat.cast_zero, le_refl]
      | succ t ih =>
        have hstep : ntm.Step (hcfg ⟨t, by omega⟩) (hcfg ⟨t + 1, ht⟩) := p.step ⟨t, by omega⟩
        have hih := ih (by omega)
        dsimp only at hih ⊢
        rcases hq : (hcfg ⟨t, by omega⟩).state with _ | q
        · rw [(step_of_halt hq).mp hstep]; push_cast; omega
        · simp only [MultiTapeNTM.Step, hq] at hstep
          obtain ⟨act, _, happly⟩ := hstep
          have hmv := workTapePos_apply_le act (hcfg ⟨t, by omega⟩) j
          have htri := abs_add_le ((act.apply (hcfg ⟨t, by omega⟩)).workTapePos j -
            (hcfg ⟨t, by omega⟩).workTapePos j) ((hcfg ⟨t, by omega⟩).workTapePos j)
          rw [sub_add_cancel, ← happly] at htri
          rw [← happly] at hmv
          push_cast; omega
    let haltAct : Action k Bool State := ⟨0, fun _ => (none, 0), none, none⟩
    have htrans_ex : ∀ t : Fin (2 ^ m), ∃ tr : ValidTrans ntm,
        tr.curState = (hcfg t).state ∧
        tr.inSym = (hcfg t).inputSymbol ∧
        tr.workSyms = (hcfg t).workTapeSymbols ∧
        (∀ ht' : t.val + 1 < 2 ^ m, tr.action.apply (hcfg t) = hcfg ⟨t.val + 1, ht'⟩) := by
      intro t
      rcases hq : (hcfg t).state with _ | q
      · let trH : ValidTrans ntm :=
          ⟨none, (hcfg t).inputSymbol, (hcfg t).workTapeSymbols, haltAct,
            ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
        exact ⟨trH, rfl, rfl, rfl, fun ht' =>
          (trH.apply_of_halted (hcfg t) rfl hq).trans
            ((step_of_halt hq).mp (p.step ⟨t.val, by omega⟩)).symm⟩
      · have ht' : t.val + 1 < 2 ^ m := by
          by_contra hge
          have hlast : t = ⟨2 ^ m - 1, Nat.sub_lt h2m_pos Nat.one_pos⟩ :=
            Fin.ext (by dsimp only; have := t.isLt; omega)
          rw [hlast, hcfglast] at hq
          exact absurd (hq.symm.trans hhalt) (Option.some_ne_none q)
        have hstep : ntm.Step (hcfg t) (hcfg ⟨t.val + 1, ht'⟩) := p.step ⟨t.val, by omega⟩
        simp only [MultiTapeNTM.Step, hq] at hstep
        obtain ⟨act, hTr, happly⟩ := hstep
        exact ⟨⟨some q, (hcfg t).inputSymbol, (hcfg t).workTapeSymbols, act, hTr⟩,
          rfl, rfl, rfl, fun _ => happly.symm⟩
    choose tr htr_st htr_in htr_wk htr_apply using htrans_ex
    have hpos_range : ∀ (j : Fin k) (t : Fin (2 ^ m)),
        (0 : ℤ) ≤ (hcfg t).workTapePos j + (2 ^ m : ℤ) ∧
        (hcfg t).workTapePos j + (2 ^ m : ℤ) < (2 ^ (m + 1) : ℤ) := fun j t => by
      have hbd := abs_le.1 (hpos_bd j t)
      have ht_lt : ((t.val : ℕ) : ℤ) < (2 ^ m : ℤ) := by exact_mod_cast t.isLt
      have hpow : (2 ^ (m + 1) : ℤ) = (2 ^ m : ℤ) + (2 ^ m : ℤ) := by rw [pow_succ]; omega
      omega
    let wPos : Fin k → Fin (2 ^ m) → Fin (2 ^ (m + 1)) := fun j t =>
      ⟨((hcfg t).workTapePos j + (2 ^ m : ℤ)).toNat, by
        have ⟨hlo, hhi⟩ := hpos_range j t
        have hlt_int : ((((hcfg t).workTapePos j + (2 ^ m : ℤ)).toNat : ℕ) : ℤ) <
            ((2 ^ (m + 1) : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg hlo]; exact_mod_cast hhi
        exact_mod_cast hlt_int⟩
    have hwPos_val : ∀ j t, ((wPos j t).val : ℤ) = (hcfg t).workTapePos j + (2 ^ m : ℤ) :=
      fun j t => Int.toNat_of_nonneg (hpos_range j t).1
    let initLayer : Fin k → Fin (2 ^ m) → TapeRec m := fun j t =>
      ⟨wPos j t, t, (tr t).workSyms j, (tr t).writtenSym j⟩
    let layers : Fin k → Fin ((bitonicLayers m).length + 1) → Fin (2 ^ m) → TapeRec m :=
      fun j ℓ => flatBitonicRun tapeRecKey ((bitonicLayers m).take ℓ.val) true (initLayer j)
    have hcell_inv : ∀ (j : Fin k) (z : ℤ) (t : Fin (2 ^ m)),
        (hcfg t).workTapes j z =
          lastWriteAt (fun s => (hcfg s).workTapePos j) (fun s => (tr s).writtenSym j)
            z t.val t.isLt.le := fun j z ⟨t, ht⟩ => by
      induction t with
      | zero => rw [hcfg0]; rfl
      | succ t ih =>
        rw [← htr_apply ⟨t, by omega⟩ ht,
          apply_workTapes_eq_ite _ _ j z (congrFun (htr_wk _) j), ih (by omega), lastWriteAt]
    have hmem : ∀ j : Fin k,
        (layers j (Fin.last _) ⟨0, h2m_pos⟩).readSym = none ∧
        ∀ (u : ℕ) (hu : u + 1 < 2 ^ m),
          let prev := layers j (Fin.last _) ⟨u, by omega⟩
          let curr := layers j (Fin.last _) ⟨u + 1, hu⟩
          curr.readSym = if curr.pos = prev.pos then prev.writtenSym else none := fun j => by
      have hlast_eq : layers j (Fin.last _) = flatBitonicSort tapeRecKey (initLayer j) := by
        dsimp only [layers, flatBitonicSort]; rw [Fin.val_last, List.take_length]
      rw [hlast_eq]
      refine (sorted_mem_checks_iff (initLayer j) (fun _ => rfl)).2 fun t => ?_
      dsimp only [initLayer]
      rw [htr_wk t]
      change (hcfg t).workTapes j ((hcfg t).workTapePos j) = _
      rw [hcell_inv j ((hcfg t).workTapePos j) t]
      refine lastWriteAt_congr_pos _ fun s _ => ?_
      have h1 := hwPos_val j s; have h2 := hwPos_val j t
      exact ⟨fun h => Fin.ext (by omega), fun h => by have := congrArg Fin.val h; omega⟩
    exact ⟨⟨tr, fun t => outView (hcfg t).output, fun t => (hcfg t).inputPos, wPos, layers⟩,
      { init_state := by dsimp only; rw [htr_st, hcfg0]; rfl
        init_outV := by dsimp only; rw [hcfg0]; rfl
        init_inPos := by dsimp only; rw [hcfg0]; rfl
        init_workPos := fun j => by
          have h := hwPos_val j ⟨0, h2m_pos⟩
          rw [hcfg0] at h; simp only [MultiTapeNTM.initCfg, Cfg.init, zero_add] at h
          exact_mod_cast h
        accept_state := by dsimp only; rw [htr_st, hcfglast]; exact hhalt
        accept_outV := by dsimp only; rw [hcfglast, hout]; rfl
        step_state := fun t ht => by dsimp only; rw [htr_st, ← htr_apply ⟨t, by omega⟩ ht]; rfl
        step_outV := fun t ht => by
          dsimp only; rw [← htr_apply ⟨t, by omega⟩ ht, Action.apply_output, outView_append_toList]
        step_inPos := fun t ht => by dsimp only; rw [← htr_apply ⟨t, by omega⟩ ht]; rfl
        step_workPos := fun j t ht => by
          dsimp only
          rw [hwPos_val, hwPos_val, ← htr_apply ⟨t, by omega⟩ ht, Action.apply_workTapePos]
          dsimp only; omega
        in_read := fun t => by dsimp only; rw [htr_in, inputSymAt_eq_cfg_inputSymbol]
        layer0 := fun j t => rfl
        layer_step := fun j ℓ => by
          dsimp only [layers]
          rw [Fin.val_succ, Fin.val_castSucc, List.take_succ_eq_append_getElem ℓ.isLt,
            flatBitonicRun_append]
          rfl
        sorted_first := fun j => (hmem j).1
        sorted_adj := fun j => (hmem j).2 }⟩
  · -- Soundness: reconstruct an accepting `2 ^ m - 1`-step `ComputationPath` from a valid witness
    rintro ⟨w, hv⟩
    have hsort_eq : ∀ j : Fin k,
        w.sortLayer j (Fin.last _) = flatBitonicSort tapeRecKey (w.sortLayer j 0) := fun j => by
      have hrec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ (bitonicLayers m).length),
          w.sortLayer j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ =
            flatBitonicRun tapeRecKey ((bitonicLayers m).take ℓ) true (w.sortLayer j 0) := by
        intro ℓ
        induction ℓ with
        | zero => intro _; rfl
        | succ ℓ ih =>
          intro hℓ
          change w.sortLayer j (⟨ℓ, hℓ⟩ : Fin _).succ = _
          rw [hv.layer_step j ⟨ℓ, hℓ⟩,
            show (⟨ℓ, hℓ⟩ : Fin _).castSucc = ⟨ℓ, Nat.lt_succ_of_le (Nat.le_of_succ_le hℓ)⟩
              from rfl, ih (Nat.le_of_succ_le hℓ), List.take_succ_eq_append_getElem hℓ,
            flatBitonicRun_append]
          rfl
      rw [show Fin.last (bitonicLayers m).length = ⟨(bitonicLayers m).length, Nat.lt_succ_self _⟩
        from rfl, hrec _ le_rfl, flatBitonicSort, List.take_length]
    have hread_wk_at : ∀ (j : Fin k) (t : Fin (2 ^ m)),
        (w.trans t).workSyms j =
          lastWriteAt (w.workPos j) (fun s => (w.trans s).writtenSym j)
            (w.workPos j t) t.val t.isLt.le := fun j t => by
      have hspec := (sorted_mem_checks_iff (w.sortLayer j 0) fun s => by rw [hv.layer0]).1
        (hsort_eq j ▸ ⟨hv.sorted_first j, hv.sorted_adj j⟩) t
      simpa only [hv.layer0] using hspec
    let cfgAt : (t : ℕ) → t < 2 ^ m → Cfg k Bool State x :=
      fun t => Nat.rec (fun _ => ntm.initCfg x)
        (fun t ih ht => (w.trans ⟨t, by omega⟩).action.apply (ih (by omega))) t
    have hcfgAtS : ∀ (t : ℕ) {ht : t + 1 < 2 ^ m},
        cfgAt (t + 1) ht = (w.trans ⟨t, by omega⟩).action.apply (cfgAt t (by omega)) :=
      fun _ {_} => rfl
    have hread_wk_of : ∀ (t : ℕ) (ht : t < 2 ^ m),
        (∀ j, (cfgAt t ht).workTapePos j = ((w.workPos j ⟨t, ht⟩).val : ℤ) - (2 ^ m : ℤ)) →
        (∀ j z, (cfgAt t ht).workTapes j z =
          lastWriteAt (fun s => ((w.workPos j s).val : ℤ) - (2 ^ m : ℤ))
            (fun s => (w.trans s).writtenSym j) z t ht.le) →
        ∀ j : Fin k, (w.trans ⟨t, ht⟩).workSyms j = (cfgAt t ht).workTapeSymbols j :=
      fun t ht hwkP hwkT j => by
        change _ = (cfgAt t ht).workTapes j ((cfgAt t ht).workTapePos j)
        rw [hwkT j _, hwkP j, hread_wk_at j ⟨t, ht⟩]
        exact lastWriteAt_congr_pos _ fun s _ => ⟨fun h => by rw [h], fun h => Fin.ext (by omega)⟩
    have hinv : ∀ (t : ℕ) (ht : t < 2 ^ m),
        (cfgAt t ht).state = (w.trans ⟨t, ht⟩).curState ∧
        outView (cfgAt t ht).output = w.outV ⟨t, ht⟩ ∧
        (cfgAt t ht).inputPos = w.inPos ⟨t, ht⟩ ∧
        (∀ j, (cfgAt t ht).workTapePos j = ((w.workPos j ⟨t, ht⟩).val : ℤ) - (2 ^ m : ℤ)) ∧
        (∀ j z, (cfgAt t ht).workTapes j z =
          lastWriteAt (fun s => ((w.workPos j s).val : ℤ) - (2 ^ m : ℤ))
            (fun s => (w.trans s).writtenSym j) z t ht.le) := by
      intro t
      induction t with
      | zero =>
        intro ht
        refine ⟨hv.init_state.symm, hv.init_outV.symm, hv.init_inPos.symm, fun j => ?_,
          fun _ _ => rfl⟩
        change (0 : ℤ) = ((w.workPos j ⟨0, ht⟩).val : ℤ) - (2 ^ m : ℤ)
        have h0 : ((w.workPos j ⟨0, ht⟩).val : ℤ) = (2 ^ m : ℤ) := by
          exact_mod_cast hv.init_workPos j
        omega
      | succ t ih =>
        intro ht
        obtain ⟨hst, houtV, hinP, hwkP, hwkT⟩ := ih (by omega)
        have hread_wk := hread_wk_of t (by omega) hwkP hwkT
        refine ⟨?_, ?_, ?_, fun j => ?_, fun j z => ?_⟩
        · exact (Action.apply_state _ _).trans (hv.step_state t ht).symm
        · rw [hcfgAtS t (ht := ht), Action.apply_output, outView_append_toList, houtV,
            ← hv.step_outV t ht]
        · exact (Action.apply_inputPos _ _).trans (by rw [hinP, ← hv.step_inPos t ht])
        · rw [hcfgAtS t (ht := ht), Action.apply_workTapePos]
          dsimp only; rw [hwkP j]; have := hv.step_workPos j t ht; omega
        · rw [hcfgAtS t (ht := ht), apply_workTapes_eq_ite _ _ j z (hread_wk j), hwkP j,
            hwkT j z, lastWriteAt]
    have hstep_rel : ∀ t : Fin (2 ^ m - 1),
        ntm.Step (cfgAt t.val (by omega)) (cfgAt (t.val + 1) (by omega)) := fun t => by
      obtain ⟨hst, _, hinP, hwkP, hwkT⟩ := hinv t.val (by omega)
      have hread_in : (w.trans ⟨t.val, by omega⟩).inSym = (cfgAt t.val (by omega)).inputSymbol := by
        rw [hv.in_read, ← hinP, inputSymAt_eq_cfg_inputSymbol]
      rcases hq : (w.trans ⟨t.val, by omega⟩).curState with _ | q
      · rw [step_of_halt (hst.trans hq)]
        exact (w.trans ⟨t.val, by omega⟩).apply_of_halted _ hq (hst.trans hq)
      · have hwk_eq : (w.trans ⟨t.val, by omega⟩).workSyms =
            (cfgAt t.val (by omega)).workTapeSymbols :=
          funext (hread_wk_of t.val (by omega) hwkP hwkT)
        have hTr := (w.trans ⟨t.val, by omega⟩).valid; rw [hq] at hTr
        simp only [MultiTapeNTM.Step, hst, hq]
        exact ⟨(w.trans ⟨t.val, by omega⟩).action, by rwa [← hread_in, ← hwk_eq], rfl⟩
    let p : ntm.ComputationPath x :=
      { length := 2 ^ m - 1
        toFun := fun i => cfgAt i.val (by omega)
        step := hstep_rel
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
