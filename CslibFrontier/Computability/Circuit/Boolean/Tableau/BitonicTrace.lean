/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.XorLayer
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Memory-Checked `NTIME(2^m)` Trace Equivalence via Bitonic Sorting

This module provides the combinatorial core of Williams's Fact 3.1 quasilinear succinct 3-CNF
reduction for `NTIME(2^n)` ([Williams2014]), reusing the parallel XOR-mask Batcher bitonic sorting
network from `CslibFrontier.Algorithms.Lean.Sort.Bitonic.XorLayer`
(`Cslib.BitonicSort.numBitonicLayers`, `Cslib.BitonicSort.bitonicLayerParams`,
`Cslib.BitonicSort.bitonicDir`, `Cslib.BitonicSort.xorBitonicLayer`,
`Cslib.BitonicSort.xorBitonicSort`).

For any `k`-work-tape `MultiTapeNTM`, input `x : List Bool`, and `m ≥ 1`, a computation path of
length `2 ^ m - 1` ending halted with output `[true]` exists if and only if there exists a
`BitonicTraceWitness` satisfying purely local step, input-read, XOR-mask Bitonic-layer, and sorted
adjacent-memory constraints.

## Main definitions

* `Cslib.Circuits.Boolean.Tableau.outView`, `Cslib.Circuits.Boolean.Tableau.outViewStep`:
  3-state finite automaton tracking whether the write-only output tape is `[]`, `[true]`, or other.
* `Cslib.Circuits.Boolean.Tableau.inputSymAt`: symbol on the read-only input tape at a shifted
  position.
* `Cslib.Circuits.Boolean.Tableau.ValidTrans`: type of valid running or halting transitions of a
  `MultiTapeNTM`.
* `Cslib.Circuits.Boolean.Tableau.TapeRec`, `Cslib.Circuits.Boolean.Tableau.tapeRecKey`,
  `Cslib.Circuits.Boolean.Tableau.BitonicTraceWitness`,
  `Cslib.Circuits.Boolean.Tableau.BitonicTraceWitness.Valid`: work-tape records, their
  lexicographic `(pos, time)` sorting key, and memory-checked trace witnesses.

## Main results

* `Cslib.Circuits.Boolean.Tableau.acceptsAtTime_iff_exists_bitonicTraceWitness`: exact equivalence
  between `2 ^ m - 1`-step accepting NTM computation paths and valid `BitonicTraceWitness`es.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Fact 3.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.Tableau

open Turing MultiTapeNTM Cslib.BitonicSort

/-! ### Finite Automaton for Output `[true]` and Valid NTM Transitions -/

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
  sortLayer : Fin k → Fin (numBitonicLayers m + 1) → Fin (2 ^ m) → TapeRec m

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
  layer_step : ∀ (j : Fin k) (ℓ : Fin (numBitonicLayers m)),
    let p := (bitonicLayerParams m)[ℓ.val]'(ℓ.isLt.trans_eq (length_bitonicLayerParams m).symm)
    w.sortLayer j ℓ.succ =
      xorBitonicLayer tapeRecKey m (bitonicDir m true p.1) (p.1 - p.2)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (mem_bitonicLayerParams_lt (List.getElem_mem _)).1)
        (w.sortLayer j ℓ.castSucc)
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
  rw [Action.apply_workTapes_eq_ite]
  by_cases hz : cfg.workTapePos j = z
  · subst hz
    rw [ite_eq_left rfl, ite_eq_left rfl, ValidTrans.writtenSym, hwk]
    rfl
  · rw [ite_eq_right (Ne.symm hz), ite_eq_right hz]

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

/-- The local first/adjacent memory checks on `xorBitonicSort tapeRecKey m true init` hold if and
only if every record's `readSym` equals the last `writtenSym` at the same position before its
step. -/
private theorem sorted_mem_checks_iff {m : ℕ} (init : Fin (2 ^ m) → TapeRec m)
    (htime : ∀ t, (init t).time = t) :
    let sorted := xorBitonicSort tapeRecKey m true init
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
  have hperm : (List.ofFn sorted).Perm (List.ofFn init) :=
    xorBitonicSort_perm tapeRecKey m true init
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
      exact monotone_xorBitonicSort tapeRecKey m init huv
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
        rw [hcfg0]
        simp only [MultiTapeNTM.initCfg, Cfg.init, abs_zero, Nat.cast_zero, le_refl]
      | succ t ih =>
        have hstep : ntm.Step (hcfg ⟨t, by omega⟩) (hcfg ⟨t + 1, ht⟩) := p.step ⟨t, by omega⟩
        have hmv := abs_le.mp (Step.workTapePos_le hstep j)
        have hih := abs_le.mp (ih (by omega))
        dsimp only at hih ⊢
        exact abs_le.mpr (by constructor <;> push_cast <;> omega)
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
    let layers : Fin k → Fin (numBitonicLayers m + 1) → Fin (2 ^ m) → TapeRec m :=
      fun j ℓ =>
        applyBitonicLayers tapeRecKey m true ((bitonicLayerParams m).take ℓ.val) (initLayer j)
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
      have hlast_eq : layers j (Fin.last _) = xorBitonicSort tapeRecKey m true (initLayer j) := by
        dsimp only [layers, xorBitonicSort]
        rw [Fin.val_last, ← length_bitonicLayerParams, List.take_length]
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
        layer_step := fun j ℓ =>
          applyBitonicLayers_take_succ tapeRecKey m true (initLayer j) ℓ _
        sorted_first := fun j => (hmem j).1
        sorted_adj := fun j => (hmem j).2 }⟩
  · -- Soundness: reconstruct an accepting `2 ^ m - 1`-step `ComputationPath` from a valid witness
    rintro ⟨w, hv⟩
    have hsort_eq : ∀ j : Fin k,
        w.sortLayer j (Fin.last _) = xorBitonicSort tapeRecKey m true (w.sortLayer j 0) :=
      fun j => by
      have hrec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ numBitonicLayers m),
          w.sortLayer j ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ =
            applyBitonicLayers tapeRecKey m true ((bitonicLayerParams m).take ℓ)
              (w.sortLayer j 0) := by
        intro ℓ
        induction ℓ with
        | zero => intro _; rfl
        | succ ℓ ih =>
          intro hℓ
          change w.sortLayer j (⟨ℓ, hℓ⟩ : Fin _).succ = _
          rw [hv.layer_step j ⟨ℓ, hℓ⟩,
            applyBitonicLayers_take_succ tapeRecKey m true (w.sortLayer j 0) ⟨ℓ, hℓ⟩]
          exact congrArg _ (ih (Nat.le_of_succ_le hℓ))
      rw [show Fin.last (numBitonicLayers m) = ⟨numBitonicLayers m, Nat.lt_succ_self _⟩ from rfl,
        hrec _ le_rfl, xorBitonicSort, List.take_of_length_le (length_bitonicLayerParams m).le]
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
