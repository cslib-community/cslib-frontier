/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.Turing.MultiTape.ReadWrite

/-!
# Tests for read-write multi-tape Turing machines and the `MultiTapeTM` bridge

A plain-`import` module client of `CslibFrontier.Computability.Machines.Turing.MultiTape.ReadWrite`,
exercising:
* `HeadMove` equivalences to `SignType` and `Option Turing.Dir`;
* an infinite-family in-place bit-flipping transducer (`flipBitsRW`) halting at positive head
  position `x.length` (and at `0` on `[]`), bridged via `polyTime_toMultiTapeTM` and
  `computes_toMultiTapeTM_iff`;
* a negative-head halting machine (`negHeadRW`) exercising `toMultiTapeTM`'s left-of-origin return;
* a 0-step halting machine (`noopRW`) with `qStart = qHalt`;
* a 2-tape single-cell parity decider (`parityDeciderRW`) leaving non-blank garbage at cell `1`
  of tape `1`, bridged via `polyTime_of_decidesInTime`;
* a 0-work-tape `MultiTapeTM` exercising left-boundary clamping through `ofMultiTapeTM` and
  `computableInPolyTime_iff`;
* locality (`agreeOn_runFrom`), cell invariance (`tapes_runFrom_eq_of_notMem_visitedCells`), and
  head-travel bounds (`head_dist_le_steps`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ReadWrite

open Cslib Turing

/-! ### `HeadMove` equivalences -/

example : Fintype.card HeadMove = 3 := by decide

example (m : HeadMove) : HeadMove.equivSignType.symm (HeadMove.equivSignType m) = m :=
  HeadMove.equivSignType.symm_apply_apply m

example (s : SignType) : HeadMove.equivSignType (HeadMove.equivSignType.symm s) = s :=
  HeadMove.equivSignType.apply_symm_apply s

example (m : HeadMove) : HeadMove.equivOptionDir.symm (HeadMove.equivOptionDir m) = m :=
  HeadMove.equivOptionDir.symm_apply_apply m

example (d : Option Dir) : HeadMove.equivOptionDir (HeadMove.equivOptionDir.symm d) = d :=
  HeadMove.equivOptionDir.apply_symm_apply d

example (m : HeadMove) : m.toInt = (m.toSignType : ℤ) ∧ |m.toInt| ≤ 1 :=
  ⟨m.toInt_eq_toSignType, m.abs_toInt_le⟩

/-! ### Infinite-family in-place bit flipper -/

/-- Single-tape machine that flips every bit of its input in place and halts at cell `x.length`. -/
def flipBitsRW : MultiTapeRW 1 Bool Bool where
  qStart := false
  qHalt := true
  delta _ syms :=
    match syms 0 with
    | some b => ⟨false, fun _ => some (!b), fun _ => .right⟩
    | none => ⟨true, fun _ => none, fun _ => .stay⟩

private theorem flipBitsRW_scan (x : List Bool) :
    ∀ n ≤ x.length,
      flipBitsRW.run x n =
        { state := false
          tapes := fun _ z =>
            if z < (n : ℤ) then tapeOfList (x.map (!·)) z else tapeOfList x z
          heads := fun _ => (n : ℤ) } := by
  intro n
  induction n with
  | zero =>
    intro _
    refine TMConfig.ext rfl (funext fun i => funext fun z => ?_) rfl
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [MultiTapeRW.run_zero, MultiTapeRW.initCfg, ↓reduceIte, Nat.cast_zero]
    split_ifs with hz
    · exact ((tapeOfList_eq_none_iff _ z).mpr (.inl hz)).trans
        ((tapeOfList_eq_none_iff _ z).mpr (.inl hz)).symm
    · rfl
  | succ n ih =>
    intro hn
    have hlt : n < x.length := by omega
    rw [MultiTapeRW.run_succ, ih (by omega), flipBitsRW.step_of_ne_halt Bool.false_ne_true]
    have hsym : (if (n : ℤ) < (n : ℤ) then tapeOfList (x.map (!·)) n else tapeOfList x n) =
        some x[n] := by
      simp only [lt_irrefl, ↓reduceIte, tapeOfList_ofNat, List.getElem?_eq_getElem hlt]
    refine TMConfig.ext ?_ (funext fun _ => funext fun z => ?_) (funext fun _ => ?_)
    · simp only [flipBitsRW, TMConfig.headSymbols, hsym]
    · simp only [flipBitsRW, TMConfig.headSymbols, hsym]
      by_cases hz : z = (n : ℤ)
      · subst hz
        simp only [Function.update_self, Nat.cast_add, Nat.cast_one, lt_add_iff_pos_right,
          zero_lt_one, ↓reduceIte, tapeOfList_ofNat]
        rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_map]
      · rw [Function.update_of_ne hz]
        have hiff : z < ((n + 1 : ℕ) : ℤ) ↔ z < (n : ℤ) := by omega
        simp only [hiff]
    · simp only [flipBitsRW, TMConfig.headSymbols, hsym, HeadMove.toInt, Nat.cast_add, Nat.cast_one]

theorem flipBitsRW_computesInTime (x : List Bool) :
    flipBitsRW.ComputesInTime x (x.map (!·)) (x.length + 1) 0 := by
  have hrun : flipBitsRW.run x (x.length + 1) =
      { state := true
        tapes := fun _ => tapeOfList (x.map (!·))
        heads := fun _ => (x.length : ℤ) } := by
    rw [MultiTapeRW.run_succ, flipBitsRW_scan x x.length le_rfl,
      flipBitsRW.step_of_ne_halt Bool.false_ne_true]
    have hsym : (if (x.length : ℤ) < (x.length : ℤ) then tapeOfList (x.map (!·)) x.length
        else tapeOfList x x.length) = none := by
      simp
    refine TMConfig.ext ?_ (funext fun _ => funext fun z => ?_) (funext fun _ => ?_)
    · simp only [flipBitsRW, TMConfig.headSymbols, hsym]
    · simp only [flipBitsRW, TMConfig.headSymbols, hsym]
      by_cases hz : z = (x.length : ℤ)
      · subst hz
        simp
      · rw [Function.update_of_ne hz]
        split_ifs with hlt
        · rfl
        · exact ((tapeOfList_eq_none_iff _ z).mpr (.inr (by omega))).trans
            ((tapeOfList_eq_none_iff _ z).mpr (.inr (by simp; omega))).symm
    · simp only [flipBitsRW, TMConfig.headSymbols, hsym, HeadMove.toInt, add_zero]
  refine ⟨by rw [MultiTapeRW.HaltsIn, MultiTapeRW.Halted, hrun]; rfl, ?_⟩
  rw [flipBitsRW.outputAt_eq_iff_readsWordAt, hrun]
  exact ReadsWordAt.tapeOfList _

example : flipBitsRW.outputAt [] 1 = [] := rfl

example : flipBitsRW.outputAt [true, false, true] 4 = [false, true, false] := rfl

theorem flipBitsRW_polyTime :
    MultiTapeTM.ComputableInPolyTime (List.map (!·))
      Cslib.Encoding.encBits Cslib.Encoding.encBits :=
  flipBitsRW.polyTime_toMultiTapeTM
    (Cslib.polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by simp⟩)
    (fun x => flipBitsRW_computesInTime x)

example (x : List Bool) : (flipBitsRW.toMultiTapeTM true 0).Computes x (x.map (!·)) :=
  (flipBitsRW.computes_toMultiTapeTM_iff true x (x.map (!·)) 0).mpr
    ⟨x.length + 1, flipBitsRW_computesInTime x⟩

/-! ### Negative-head halting boundary -/

/-- Single-tape machine that writes `true` at cell `0`, walks left to cell `-2`, and halts. -/
def negHeadRW : MultiTapeRW 1 Bool (Fin 4) where
  qStart := 0
  qHalt := 3
  delta q syms :=
    match q with
    | ⟨0, _⟩ => ⟨1, fun _ => some true, fun _ => .left⟩
    | ⟨1, _⟩ => ⟨2, syms, fun _ => .left⟩
    | ⟨2, _⟩ => ⟨3, syms, fun _ => .stay⟩
    | ⟨3, _⟩ => ⟨3, syms, fun _ => .stay⟩

example : (negHeadRW.run [] 3).heads 0 = -2 := by decide

example : (negHeadRW.toMultiTapeTM true 0).Computes [] [true] :=
  (negHeadRW.computes_toMultiTapeTM_iff true [] [true] 0).mpr ⟨3, rfl, rfl⟩

example : (negHeadRW.toMultiTapeTM true 0).RunsInTime [] 14 :=
  negHeadRW.runsInTime_toMultiTapeTM true (t := 3) (outTape := 0) rfl

/-! ### Zero-step halting boundary (`qStart = qHalt`) -/

/-- Machine with `qStart = qHalt`: halts in 0 steps and leaves the input on tape `0`. -/
def noopRW : MultiTapeRW 1 Bool Unit where
  qStart := ()
  qHalt := ()
  delta _ syms := ⟨(), syms, fun _ => .stay⟩

example (x : List Bool) : noopRW.ComputesInTime x x 0 0 := by
  refine ⟨rfl, ?_⟩
  rw [noopRW.outputAt_eq_iff_readsWordAt]
  simpa only [MultiTapeRW.run_zero, MultiTapeRW.initCfg, ↓reduceIte] using ReadsWordAt.tapeOfList x

example (x : List Bool) : (noopRW.toMultiTapeTM true 0).Computes x x :=
  (noopRW.computes_toMultiTapeTM_iff true x x 0).mpr ⟨0, rfl, by
    rw [noopRW.outputAt_eq_iff_readsWordAt]
    simpa only [MultiTapeRW.run_zero, MultiTapeRW.initCfg, ↓reduceIte] using
      ReadsWordAt.tapeOfList x⟩

/-! ### Two-tape single-cell Boolean decider with non-blank trailing cell -/

/-- Control states for `parityDeciderRW`. -/
inductive ParityState : Type
  | moveRight
  | writeGarbage
  | scan (acc : Bool)
  | halt
  deriving DecidableEq

instance : Finite ParityState := by
  let e : ParityState ≃ Unit ⊕ Unit ⊕ Bool ⊕ Unit :=
    { toFun
        | .moveRight => .inl ()
        | .writeGarbage => .inr (.inl ())
        | .scan b => .inr (.inr (.inl b))
        | .halt => .inr (.inr (.inr ()))
      invFun
        | .inl () => .moveRight
        | .inr (.inl ()) => .writeGarbage
        | .inr (.inr (.inl b)) => .scan b
        | .inr (.inr (.inr ())) => .halt
      left_inv s := by cases s <;> rfl
      right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | b | ⟨⟩ <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- Two-tape parity decider: writes non-blank garbage (`some true`) at tape `1` cell `1`, scans
tape `0` computing XOR parity, and writes the answer to tape `1` cell `0`. -/
def parityDeciderRW : MultiTapeRW 2 Bool ParityState where
  qStart := .moveRight
  qHalt := .halt
  delta q syms :=
    match q with
    | .moveRight => ⟨.writeGarbage, syms, ![.stay, .right]⟩
    | .writeGarbage => ⟨.scan false, ![syms 0, some true], ![.stay, .left]⟩
    | .scan acc =>
      match syms 0 with
      | some b => ⟨.scan (xor acc b), syms, ![.right, .stay]⟩
      | none => ⟨.halt, ![syms 0, some acc], ![.stay, .stay]⟩
    | .halt => ⟨.halt, syms, ![.stay, .stay]⟩

private def garbageTape : ℤ → Option Bool :=
  Function.update (fun _ : ℤ => (none : Option Bool)) (1 : ℤ) (some true)

private theorem parityDeciderRW_scan (x : List Bool) :
    ∀ n ≤ x.length,
      parityDeciderRW.run x (n + 2) =
        { state := .scan ((x.take n).foldl xor false)
          tapes := ![tapeOfList x, garbageTape]
          heads := ![(n : ℤ), 0] } := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, MultiTapeRW.run_succ, MultiTapeRW.run_succ,
      MultiTapeRW.run_zero]
    refine TMConfig.ext rfl (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · simp [parityDeciderRW, MultiTapeRW.step, MultiTapeRW.initCfg, TMConfig.headSymbols]
      · funext z
        simp [parityDeciderRW, MultiTapeRW.step, MultiTapeRW.initCfg, TMConfig.headSymbols,
          HeadMove.toInt, garbageTape]
    · fin_cases i <;>
        simp [parityDeciderRW, MultiTapeRW.step, MultiTapeRW.initCfg, TMConfig.headSymbols,
          HeadMove.toInt]
  | succ n ih =>
    intro hn
    have hlt : n < x.length := by omega
    rw [show n + 1 + 2 = (n + 2) + 1 from by omega, MultiTapeRW.run_succ, ih (by omega),
      parityDeciderRW.step_of_ne_halt (by simp [MultiTapeRW.Halted, parityDeciderRW])]
    have hsym : tapeOfList x n = some x[n] := by
      rw [tapeOfList_ofNat, List.getElem?_eq_getElem hlt]
    refine TMConfig.ext ?_ (funext fun i => ?_) (funext fun i => ?_)
    · simp only [parityDeciderRW, TMConfig.headSymbols, Matrix.cons_val_zero, hsym,
        List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    · fin_cases i <;> simp [parityDeciderRW, TMConfig.headSymbols, hsym]
    · fin_cases i <;> simp [parityDeciderRW, TMConfig.headSymbols, hsym, HeadMove.toInt]

theorem parityDeciderRW_decides (x : List Bool) :
    parityDeciderRW.HaltsIn x (x.length + 3) ∧
      (parityDeciderRW.run x (x.length + 3)).tapes 1 0 = some (x.foldl xor false) ∧
      (parityDeciderRW.run x (x.length + 3)).tapes 1 1 = some true := by
  have hrun : parityDeciderRW.run x (x.length + 3) =
      { state := .halt
        tapes := ![tapeOfList x, Function.update garbageTape 0 (some (x.foldl xor false))]
        heads := ![(x.length : ℤ), 0] } := by
    rw [show x.length + 3 = (x.length + 2) + 1 from by omega, MultiTapeRW.run_succ,
      parityDeciderRW_scan x x.length le_rfl,
      parityDeciderRW.step_of_ne_halt (by simp [MultiTapeRW.Halted, parityDeciderRW])]
    have hsym : tapeOfList x x.length = none := (tapeOfList_eq_none_iff _ _).mpr (.inr le_rfl)
    refine TMConfig.ext ?_ (funext fun i => ?_) (funext fun i => ?_)
    · simp only [parityDeciderRW, TMConfig.headSymbols, Matrix.cons_val_zero, hsym]
    · fin_cases i <;> simp [parityDeciderRW, TMConfig.headSymbols, hsym]
    · fin_cases i <;> simp [parityDeciderRW, TMConfig.headSymbols, hsym, HeadMove.toInt]
  refine ⟨by rw [MultiTapeRW.HaltsIn, MultiTapeRW.Halted, hrun]; rfl, ?_, ?_⟩
  · simp [hrun]
  · simp [hrun, garbageTape]

example :
    MultiTapeTM.ComputableInPolyTime (fun x : List Bool => x.foldl xor false)
      Cslib.Encoding.encBits Cslib.Encoding.encBool :=
  parityDeciderRW.polyTime_of_decidesInTime (t := fun n => n + 3) (outTape := 1)
    (Cslib.polynomiallyBounded_iff_le.mpr ⟨3, 1, fun n => by simp only [pow_one]; omega⟩)
    (fun x => ⟨(parityDeciderRW_decides x).1, (parityDeciderRW_decides x).2.1⟩)

/-! ### Reverse bridge `ofMultiTapeTM` (with `k = 0` and left-boundary clamping) -/

/-- Zero-work-tape `MultiTapeTM` that steps left twice (clamping at the left boundary) and then
emits `true` iff it reads the left boundary blank. -/
def clampLeftTM : MultiTapeTM 0 Bool (Fin 3) :=
  MultiTapeTM.ofTr 0 fun q inp _ =>
    match q with
    | ⟨0, _⟩ => ⟨-1, Fin.elim0, none, some 1⟩
    | ⟨1, _⟩ => ⟨-1, Fin.elim0, none, some 2⟩
    | ⟨2, _⟩ => ⟨0, Fin.elim0, some inp.isNone, none⟩

example (x : List Bool) :
    (MultiTapeRW.ofMultiTapeTM clampLeftTM).ComputesInTime x [true] 3 1 := by
  rw [MultiTapeRW.computesInTime_ofMultiTapeTM_iff]
  have h1 : clampLeftTM.runFrom (clampLeftTM.initCfg x) 1 =
      ⟨some 1, 0, Fin.elim0, Fin.elim0, []⟩ := by
    rw [MultiTapeTM.runFrom, Function.iterate_one, MultiTapeTM.step_of_state rfl]
    simp only [clampLeftTM, MultiTapeTM.q₀_ofTr, MultiTapeTM.tr_ofTr, Action.apply]
    refine Cfg.ext rfl (Fin.ext (by simp [moveInputPos]))
      (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
  have h2 : clampLeftTM.runFrom (clampLeftTM.initCfg x) 2 =
      ⟨some 2, 0, Fin.elim0, Fin.elim0, []⟩ := by
    change clampLeftTM.step (clampLeftTM.runFrom (clampLeftTM.initCfg x) 1) = _
    rw [h1, MultiTapeTM.step_of_state rfl]
    simp only [clampLeftTM, MultiTapeTM.tr_ofTr, Action.apply]
    refine Cfg.ext rfl (Fin.ext (by simp [moveInputPos]))
      (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
  have h3 : clampLeftTM.runFrom (clampLeftTM.initCfg x) 3 =
      ⟨none, 0, Fin.elim0, Fin.elim0, [true]⟩ := by
    change clampLeftTM.step (clampLeftTM.runFrom (clampLeftTM.initCfg x) 2) = _
    rw [h2, MultiTapeTM.step_of_state rfl]
    have hnone : (⟨some 2, 0, Fin.elim0, Fin.elim0, []⟩ : Cfg 0 Bool (Fin 3) x).inputSymbol =
        none := by
      simp [Cfg.inputSymbol]
    simp only [clampLeftTM, MultiTapeTM.tr_ofTr, hnone, Action.apply]
    refine Cfg.ext rfl (Fin.ext (by simp [moveInputPos]))
      (funext fun i => i.elim0) (funext fun i => i.elim0) rfl
  rw [h3]
  exact ⟨rfl, rfl⟩

example :
    ∃ (k : ℕ) (_ : NeZero k) (State : Type) (_ : Finite State) (_ : DecidableEq State)
      (M : MultiTapeRW k Bool State) (outTape : Fin k) (t : ℕ → ℕ),
      Cslib.PolynomiallyBounded t ∧
        M.ComputesFunInTime Cslib.Encoding.encBits Cslib.Encoding.encBits
          (List.map (!·)) (fun x => t x.length) outTape :=
  MultiTapeRW.computableInPolyTime_iff.mp flipBitsRW_polyTime

/-! ### Locality, cell invariance, and head-travel bounds -/

example :
    let c₁ := flipBitsRW.initCfg [true, false]
    let c₂ : TMConfig 1 Bool Bool :=
      { state := c₁.state
        tapes := fun _ => Function.update (c₁.tapes 0) 10 (some true)
        heads := c₁.heads }
    let W : Fin 1 → Set ℤ := fun _ => Set.Icc (-2) 2
    (flipBitsRW.runFrom c₁ 2).AgreeOn W (flipBitsRW.runFrom c₂ 2) ∧
      (flipBitsRW.runFrom c₂ 2).tapes 0 10 = some true ∧
      |(flipBitsRW.runFrom c₁ 2).heads 0| ≤ 2 := by
  intro c₁ c₂ W
  have hagree : c₁.AgreeOn W c₂ := ⟨rfl, rfl, fun i z hz => by
    fin_cases i
    have hne : z ≠ 10 := by
      have : -2 ≤ z ∧ z ≤ 2 := hz
      omega
    simp [c₂, Function.update_of_ne hne]⟩
  refine ⟨flipBitsRW.agreeOn_runFrom hagree 2 fun _ z hz => ?_, ?_, ?_⟩
  · simp only [c₁, MultiTapeRW.initCfg, sub_zero] at hz
    exact abs_le.mp hz
  · have hnot : (10 : ℤ) ∉ flipBitsRW.visitedCells c₂ 2 0 := by
      intro hmem
      obtain ⟨m, hm, hEq⟩ := Finset.mem_image.mp hmem
      have hm_le : m ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hd := abs_le.mp (flipBitsRW.head_dist_le_steps c₂ m 0)
      rw [hEq] at hd
      simp only [c₂, c₁, MultiTapeRW.initCfg, sub_zero] at hd
      omega
    rw [flipBitsRW.tapes_runFrom_eq_of_notMem_visitedCells c₂ hnot]
    simp [c₂]
  · simpa only [c₁, MultiTapeRW.run, Nat.cast_ofNat] using
      flipBitsRW.abs_heads_run_le [true, false] 2 0

end CslibFrontierTests.ReadWrite
