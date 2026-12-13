/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AlternatingLogTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt

/-!
# Tests for `AlternatingLogTime`

Concrete boundary and evaluation witnesses for `readIndexBits`, `RandomAccessAltCfg.indexAddr`,
and `RandomAccessAltMachine` execution and halted-state lemmas (`next_of_halted`,
`stepCoins_of_halted`, `altCount_of_halted`).
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AltLogTime

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- `readIndexBits` stops at the first blank (`none`) cell and `indexAddr` decodes the
little-endian prefix (ignoring non-blank symbols after a blank gap or at negative indices). -/
example :
    let tape : ℤ → Option Bool := fun z =>
      if z = 0 then some true
      else if z = 1 then some false
      else if z = 2 then some true
      else if z = 4 then some true
      else none
    let cfg : RandomAccessAltCfg 0 Unit :=
      { state := (), indexTape := tape, indexPos := 0,
        workTapes := Fin.elim0, workTapePos := Fin.elim0, steps := 5 }
    readIndexBits tape 6 0 = [true, false, true] ∧ cfg.indexAddr = 5 := by
  decide

/-- Concrete 1-alternation `RandomAccessAltMachine` boundary witness: an existential initial state
branches to a universal query state inspecting `input[0]?` (returning `none` on empty input `[]`),
recording `altCount = 1` along every length-2 coin trace, distinguishing `[true]`, `[false]`, and
`[]`, and satisfying halted-state stability (`next_of_halted`, `stepCoins_of_halted`,
`altCount_of_halted`). -/
example :
    let M : RandomAccessAltMachine 0 (Fin 4) :=
      { q₀ := 0
        kind | 0 => .existential | 1 => .universal | 2 => .accept | 3 => .reject
        tr q ib is ws _ :=
          let next := match q with
            | 0 => 1
            | 1 => if ib == some true then 2 else 3
            | q => q
          { nextState := next, indexWrite := is, indexDir := 0,
            workWrite := ws, workDir := fun _ => 0 } }
    let accCfg : RandomAccessAltCfg 0 (Fin 4) := { M.initCfg with state := 2 }
    M.AcceptsWithin [true] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [false] 2 M.initCfg ∧
    ¬ M.AcceptsWithin [] 2 M.initCfg ∧
    M.altCount [true] [false, true] M.initCfg = 1 ∧
    M.next [true] false accCfg = accCfg ∧
    M.stepCoins [true] [false, true] accCfg = accCfg ∧
    M.altCount [true] [false, true] accCfg = 0 := by
  intro M accCfg
  have hhalted : M.IsHalted accCfg.state := Or.inl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨false, fun b => by cases b <;> rfl⟩
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · rintro ⟨b, h⟩; cases b <;> exact absurd (h false) (by intro hc; cases hc)
  · decide
  · exact M.next_of_halted [true] false hhalted
  · exact M.stepCoins_of_halted [true] [false, true] hhalted
  · exact M.altCount_of_halted [true] [false, true] hhalted

/-- Shared 1-indexed `Turing.wordTape` boundary, append, and erase identities. -/
example :
    let w := [true, false, true]
    Turing.wordTape w 0 = none ∧
    Turing.wordTape w 2 = some false ∧
    Turing.wordTape w 4 = none ∧
    Function.update (Turing.wordTape [true, false]) (3 : ℤ) (some true) = Turing.wordTape w ∧
    Function.update (Turing.wordTape (w.take 2)) (2 : ℤ) none = Turing.wordTape (w.take 1) := by
  intro w
  refine ⟨Turing.wordTape_zero w, ?_, ?_, ?_, ?_⟩
  · exact Turing.wordTape_of_pos w (by decide) (by decide)
  · exact Turing.wordTape_none (by decide)
  · exact Turing.wordTape_update_append_nat [true, false] true
  · exact Turing.wordTape_take_erase w (k := 1) (by decide)

/-- Shared arithmetic accumulators, `bsVal`, `foldCmp`, and `tapeBits_lsbValue_snoc` witnesses. -/
example :
    (subAcc 13 6 4).1 = 7 ∧
    (incAcc 7 4).1 = 8 ∧
    (bsVal 6 1).testBit 0 = false ∧
    foldCmp 5 6 3 = .lt ∧
    Function.update (tapeBits 2 (lsbValue [true, false])) (2 : ℤ) (some true) =
      tapeBits 3 (lsbValue [true, false, true]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact subAcc_eq_sub (u := 13) (n := 6) (W := 4) (by decide) (by decide)
  · exact incAcc_eq_succ (v := 7) (W := 4) (by decide)
  · simp only [bsVal_bit, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte]
  · rw [foldCmp_eq_compare]; decide
  · exact tapeBits_lsbValue_snoc [true, false] true

private def testGuessMachine : RandomAccessAltMachine 1 (Fin 4) where
  q₀ := 0
  kind
    | 0 | 1 => .existential
    | 2 => .accept
    | 3 => .reject
  tr q _ is ws b := match q with
    | 0 => { nextState := 1, indexWrite := is, indexDir := 0,
             workWrite := fun _ => some b, workDir := fun _ => 0 }
    | 1 => { nextState := match ws 0 with | some true => 2 | _ => 3,
             indexWrite := is, indexDir := 0, workWrite := ws, workDir := fun _ => 0 }
    | q => { nextState := q, indexWrite := is, indexDir := 0,
             workWrite := ws, workDir := fun _ => 0 }

/-- Concrete `GuessRun.of_spec`, `GuessRun.seq_spec`, and `DetRun.single` composition witness. -/
example :
    testGuessMachine.RunsInTimeAndAlt [] 2 0 ∧
    testGuessMachine.AcceptsWithin [] 2 testGuessMachine.initCfg := by
  let M := testGuessMachine
  let cfgFwd (bs : List Bool) : RandomAccessAltCfg 1 (Fin 4) :=
    match bs with
    | [] => M.initCfg
    | b :: _ =>
      { state := 1, indexTape := fun _ => none, indexPos := 0,
        workTapes := fun _ z => if z = 0 then some b else none,
        workTapePos := fun _ => 0, steps := 1 }
  let cfgEnd (v : ℕ) : RandomAccessAltCfg 1 (Fin 4) :=
    { state := if v = 0 then 3 else 2, indexTape := fun _ => none, indexPos := 0,
      workTapes := fun _ z => if z = 0 then some (decide (v ≠ 0)) else none,
      workTapePos := fun _ => 0, steps := 2 }
  have hgr : GuessRun false M [] 1 2 M.initCfg cfgEnd := by
    refine GuessRun.of_spec false M [] 1 1 cfgFwd cfgEnd ?_ ?_ ?_ ?_
    · intro bs _
      cases bs <;> rfl
    · intro bs b hbs
      have hnil : bs = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hbs)
      subst hnil
      simp only [List.nil_append, RandomAccessAltMachine.next, M, testGuessMachine, cfgFwd,
        RandomAccessAltMachine.initCfg, SignType.coe_zero, add_zero, Function.update_eq_self]
      congr 1; funext _ z; by_cases hz : z = 0
      · subst hz; simp only [Function.update_self, eq_self, ↓reduceIte]
      · rw [Function.update_of_ne hz, ite_eq_right hz]
    · intro bs hbs
      rcases bs with _ | ⟨b, _ | _⟩
      · simp only [List.length_nil] at hbs; omega
      · refine DetRun.single false M [] rfl fun _ => ?_
        cases b
        · simp only [RandomAccessAltMachine.next, M, testGuessMachine, cfgFwd, cfgEnd,
            lsbValue_singleton, Bool.toNat_false, ↓reduceIte, eq_self,
            show decide (0 ≠ 0) = false from rfl,
            SignType.coe_zero, add_zero, Function.update_eq_self]
          congr 1; funext _ z; by_cases hz : z = 0
          · subst hz; simp only [Function.update_self, eq_self, ↓reduceIte]
          · rw [Function.update_of_ne hz, ite_eq_right hz]
        · simp only [RandomAccessAltMachine.next, M, testGuessMachine, cfgFwd, cfgEnd,
            lsbValue_singleton, Bool.toNat_true, ↓reduceIte, eq_self, eq_false Nat.one_ne_zero,
            show decide (1 ≠ 0) = true from rfl,
            SignType.coe_zero, add_zero, Function.update_eq_self]
          congr 1; funext _ z; by_cases hz : z = 0
          · subst hz; simp only [Function.update_self, eq_self, ↓reduceIte]
          · rw [Function.update_of_ne hz, ite_eq_right hz]
      · simp only [List.length_cons] at hbs; omega
    · intro v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa only [pow_one] using hv : v < 2 ^ 1) with
        hv0 | hv1
      · obtain rfl : v = 0 := Nat.lt_one_iff.mp hv0
        decide
      · rw [hv1]; decide
  have hseq := hgr.seq_spec (P := fun v => v = 1) (T := 2) (rem := 0) (alt := 0) le_rfl
    fun v hv => by
      have hlt : v = 0 ∨ v = 1 := by simpa only [pow_one] using Nat.lt_succ_iff_lt_or_eq.mp hv
      rcases hlt with rfl | rfl
      · refine ⟨fun coins hc => ?_, ?_⟩
        · rw [List.length_eq_zero_iff.mp hc]
          exact ⟨Or.inr rfl, Nat.zero_le _⟩
        · exact ⟨fun h => absurd h (M.not_acceptsWithin_of_reject [] 0 rfl), fun h => by cases h⟩
      · refine ⟨fun coins hc => ?_, ?_⟩
        · rw [List.length_eq_zero_iff.mp hc]
          exact ⟨Or.inl rfl, Nat.zero_le _⟩
        · exact ⟨fun _ => rfl, fun _ => M.acceptsWithin_of_accept [] 0 rfl⟩
  exact ⟨hseq.1, hseq.2.mpr
    (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨1, by decide, rfl⟩)⟩

private def testFindMax (b0 b10 b11 : Bool) : RandomAccessAltMachine 1 (FindMaxSt ⊕ Bool) where
  q₀ := .inl .checkZero
  kind
    | .inl _ => .existential
    | .inr true => .accept
    | .inr false => .reject
  tr q ib is ws _ := match q with
    | .inl q' => findMaxAction b0 b10 b11 0 Sum.inl (.inr true) (.inr false) (.inr true) q' ib is ws
    | .inr b => { nextState := .inr b, indexWrite := is, indexDir := 0,
                  workWrite := ws, workDir := fun _ => 0 }

/-- Concrete `FindMaxSpec` dispatch (`findMax_short` and `findMax_prefix` + `finish_halt`). -/
example :
    (testFindMax false false true).RunsInTimeAndAlt [false] 2 0 ∧
    ¬ (testFindMax false false true).AcceptsWithin [false] 2
      (testFindMax false false true).initCfg ∧
    (testFindMax false false true).AcceptsWithin [true, false, true] 16
      (testFindMax false false true).initCfg := by
  have hfm : FindMaxSpec (testFindMax false false true) false false true 0 Sum.inl
      (.inr true) (.inr false) (.inr true) :=
    ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨hrunsS, haccS⟩ := findMax_short hfm (w := [false]) (Ttot := 2) le_rfl (by decide)
  have hpre : DetExRun (testFindMax false false true) [true, false, true] 16
      (testFindMax false false true).initCfg
      (findMaxExitCfg (.inr true) 0 (Nat.size ([true, false, true].length - 1)) 3 16) := by
    have h16 : 6 * Nat.size ([true, false, true].length - 1) + 4 = 16 := by decide
    have h := findMax_prefix hfm (w := [true, false, true]) (by decide)
    dsimp only at h
    rw [h16] at h
    exact h
  have hf := hpre.finish_halt le_rfl (Or.inl rfl) ⟨fun _ => trivial, fun _ => rfl⟩
  exact ⟨hrunsS, fun h => by cases (haccS.mp h), hf.2.mpr trivial⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogarithmicTimeHierarchy.AltLogTime
