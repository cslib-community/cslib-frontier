/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.VanEmdeBoas.WordRAM.CellProbe
public import CslibFrontier.DataStructure.VanEmdeBoas.Insert
public import CslibFrontier.DataStructure.OrderedSet.ExtractMin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
Native Word-RAM and cell-probe van Emde Boas boundary, adversarial-memory, single-recursion
deletion, strict predecessor, `OrderedSet.spec`, and calling-convention regressions.
Fixture installation below is test-harness code, not a charged initializer. Generic correctness
comes from the execution theorems, not these finite evaluations.
-/

@[expose] public section

namespace CslibFrontierTests.VanEmdeBoasRAM

open Cslib
open Cslib.WordRAM
open Cslib.DataStructure.VanEmdeBoas
open Cslib.DataStructure Cslib.DataStructure.VanEmdeBoas.WordRAM

/-- The test tree represents exactly the three keys zero, one and three. -/
def fixtureTree : Tree 1 := (((Tree.empty 1).insert 0).insert 1).insert 3

/-- Concrete headers for the represented test tree. -/
def fixtureWords : List ℕ :=
  [1, 0, 3, 2, 5, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0]

-- A fake occupied leaf immediately beyond the tree would make the old unguarded program
-- report key 4 as present. All other unowned cells are deliberately nonzero/stale.
/-- The fixture's tree region, a hostile fake leaf, and nonzero unowned memory. -/
def poisonedMemory (a : ℕ) : ℕ :=
  if 8 ≤ a ∧ a < 28 then fixtureWords[a - 8]!
  else if a = 28 then 1 else if a ∈ [29, 30, 31, 32] then 0 else 173

/-- A fully fitting eight-bit caller with nonzero stale scratch registers. -/
def caller (query : ℕ) : Data 32 where
  regs i := if i = root then 8 else if i = arg then query else if i = tag then 1 else 173
  mem := poisonedMemory

/-- A concrete valid represented instance, including deliberately hostile outside memory. -/
theorem fixture_valid : fixtureTree.Valid := by
  unfold fixtureTree
  iterate 3 apply Tree.valid_insert (hx := by decide)
  exact Tree.valid_empty 1

/-- The recursive memory hypothesis is inhabited by the finite nonzero-background fixture. -/
theorem fixture_represented : Rep fixtureTree 8 poisonedMemory := by
  refine ⟨?_, ?_, ?_⟩
  · change Header 1 (some (0, 3)) 8 poisonedMemory
    unfold Header
    decide
  · change Header 0 (some (0, 1)) 13 poisonedMemory
    unfold Header
    decide
  · intro i
    fin_cases i <;> change Header 0 (some (1, 1)) _ poisonedMemory <;>
      unfold Header <;> decide

/-- The represented fixture satisfies the machine's global bounded-memory hypothesis. -/
theorem caller_bounded (query : ℕ) (hq : Fits 8 query) : (caller query).Bounded 8 := by
  constructor
  · intro i
    simp only [caller]
    split_ifs <;> first | exact hq | decide
  · intro a
    simp only [caller, poisonedMemory]
    split_ifs with htree
    · obtain ⟨hlo, hhi⟩ := htree
      interval_cases a <;> decide
    · decide
    · decide
    · decide

/-- The complete flat-call theorem applies to every fitting query on hostile outside memory. -/
theorem fixture_call (query : ℕ) (hq : Fits 8 query) :
    ∃ n ≤ 74, Executes 8 (program.program out) ⟨0, caller query⟩
      (if fixtureTree.member query then 1 else 0) n :=
  member_executes (caller_bounded query hq) fixture_valid fixture_represented
    (by decide) (by simp +decide [caller]) (by simp +decide [caller])
    (by simp +decide [caller])

private def structuredAnswer (query : ℕ) : Option (ℕ × ℕ) :=
  (program.eval 8 3 (caller query)).map fun yn => (yn.1.regs out, yn.2 + 1)

private def flatAnswer (query : ℕ) : Option (ℕ × ℕ) :=
  Cslib.WordRAM.run 8 (program.program out) 1024 ⟨0, caller query⟩

-- Every fitting query word, including all 252 queries outside the four-key universe.
private def queriesAgree (start : ℕ) : Bool :=
  (List.range 64).all (fun offset =>
    let query := start + offset
    (structuredAnswer query).map Prod.fst == some (if query ∈ [0, 1, 3] then 1 else 0)) =
    true

example :
    (queriesAgree 0 ∧ queriesAgree 64 ∧ queriesAgree 128 ∧ queriesAgree 192) ∧
    (poisonedMemory 28 = 1 ∧ poisonedMemory 29 = 0 ∧ poisonedMemory 1000 = 173) := by
  decide

example :
    flatAnswer 4 = structuredAnswer 4 ∧
    flatAnswer 255 = structuredAnswer 255 ∧
    flatAnswer 0 = structuredAnswer 0 ∧
    flatAnswer 1 = structuredAnswer 1 ∧
    flatAnswer 2 = structuredAnswer 2 ∧
    flatAnswer 3 = structuredAnswer 3 := by
  decide +kernel

private def adaptiveAnswers : Option (List ℕ) := do
  let (a, _) ← program.eval 8 3 (caller 1)
  let q := if a.regs out = 1 then 4 else 0
  let (b, _) ← program.eval 8 3 (a.set arg q)
  let q' := if b.regs out = 0 then 3 else 2
  let (c, _) ← program.eval 8 3 (b.set arg q')
  pure [a.regs out, b.regs out, c.regs out]

-- Empty extrema may be stale even inside the represented interval.
private def staleEmptyMemory (a : ℕ) : ℕ :=
  if a ∈ [8, 13, 18, 23, 16, 17, 21, 22, 26, 27] then 0
  else if a = 11 then 2 else if a = 12 then 5 else 173

example :
    adaptiveAnswers = some [1, 0, 1] ∧
    Rep (Tree.empty 1) 8 staleEmptyMemory ∧
    ((program.eval 8 3 ⟨(caller 255).regs, staleEmptyMemory⟩).map
      (fun yn => yn.1.regs out)) = some 0 := by
  refine ⟨by decide, ⟨?_, ?_, ?_⟩, by decide⟩
  · change Header 1 none 8 staleEmptyMemory
    unfold Header
    decide
  · change Header 0 none 13 staleEmptyMemory
    unfold Header
    decide
  · intro i
    fin_cases i <;> change Header 0 none _ staleEmptyMemory <;> unfold Header <;> decide

/-- Initial state for depth-1 initialization at base 8 on hostile nonzero memory (`173`). -/
def initStart : Data 32 where
  regs i := if i = root then 8 else if i = depth then 1 else 173
  mem _ := 173

theorem initStart_bounded : initStart.Bounded 8 := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · simp only [initStart]
    split_ifs <;> decide
  · change Fits 8 173
    decide

/-- Non-vacuous instantiation of `init_executes` on hostile nonzero memory. -/
theorem fixture_init_executes :
    ∃ n ≤ 205, Executes 8 (initProgram.program out) ⟨0, initStart⟩ 28 n :=
  init_executes (base := 8) (d := 1) initStart_bounded (by decide) rfl rfl

private theorem bounded_set {x : Data 32} (hx : x.Bounded 8) (r : Fin 32) {v : ℕ}
    (hv : Fits 8 v) : (x.set r v).Bounded 8 := by
  refine ⟨fun i => ?_, hx.2⟩
  simp only [Data.set_regs, Function.update_apply]
  split_ifs
  · exact hv
  · exact hx.1 i

/-- Non-vacuous instantiation of `insert_executes` on the fixture tree. -/
theorem fixture_insert_executes :
    ∃ n ≤ 94, Executes 8 (program.program out)
      ⟨0, ((caller 2).set tag 0)⟩ 0 n :=
  insert_executes (key := 2)
    (bounded_set (caller_bounded 2 (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl

/-- Non-vacuous instantiation of `successor_executes` on the fixture tree. -/
theorem fixture_successor_executes (query : ℕ) (hq : Fits 8 query) :
    ∃ (z : Data 32) (n : ℕ), n ≤ 152 ∧
      Executes 8 (program.program out)
        ⟨0, ((caller query).set stackBase 28).set tag 2⟩ (z.regs out) n ∧
      (if z.regs found = 0 then none else some (z.regs out)) =
        fixtureTree.successor query ∧
      Rep fixtureTree 8 z.mem ∧
      (∀ a, a < 28 ∨ 32 ≤ a → z.mem a = poisonedMemory a) :=
  successor_executes (d := 1) (w := 8) (base := 8) (stackBase₀ := 28) (query := query)
    (bounded_set (bounded_set (caller_bounded query hq) stackBase (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl rfl

/-- Non-vacuous instantiation of `predecessor_call` on the fixture tree with hostile outside
memory. -/
theorem fixture_predecessor_call (query : ℕ) (hq : Fits 8 query) :
    ∃ (z : Data 32) (n : ℕ), n + 1 ≤ 160 ∧
      WordRAM.Exec 8 program (((caller query).set stackBase 28).set tag 4) z n ∧
      z.Bounded 8 ∧ Rep fixtureTree 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = 28 ∧ z.regs sp = 28 ∧
      z.regs found = (if (fixtureTree.predecessor query).isSome then 1 else 0) ∧
      (if z.regs found = 0 then none else some (z.regs out)) =
        fixtureTree.predecessor query ∧
      (∀ a, a < 28 ∨ 32 ≤ a → z.mem a = poisonedMemory a) :=
  predecessor_call (d := 1) (w := 8) (base := 8) (stackBase₀ := 28) (query := query)
    (bounded_set (bounded_set (caller_bounded query hq) stackBase (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl rfl

-- At the eight-bit boundary, deletion can push one parent address. The stack pointer reaches
-- 255, then returns to 254. The last address still holds the caller's original word.
example :
    ((program.eval 8 3 (((caller 1).set stackBase 254).set tag 3)).map
      (fun (z, _) => (z.regs sp, z.mem 254, z.mem 255, z.mem 18))) = some (254, 8, 173, 0) := by
  decide

/-- Non-vacuous instantiation of `erase_call` on the fixture tree with hostile outside memory. -/
theorem fixture_erase_call (key : ℕ) (hk : Fits 8 key) :
    ∃ (z : Data 32) (n : ℕ), n + 1 ≤ 176 ∧
      WordRAM.Exec 8 program (((caller key).set stackBase 28).set tag 3) z n ∧
      z.Bounded 8 ∧ Rep (fixtureTree.erase key) 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = 28 ∧ z.regs sp = 28 ∧
      z.regs out = 0 ∧
      (∀ a, (a < 8 ∨ 28 ≤ a) → (a < 28 ∨ 29 ≤ a) → z.mem a = poisonedMemory a) :=
  erase_call (d := 1) (w := 8) (base := 8) (stackBase₀ := 28) (key := key)
    (bounded_set (bounded_set (caller_bounded key hk) stackBase (by decide)) tag (by decide))
    fixture_valid fixture_represented (by decide) (by decide) rfl rfl rfl rfl

/-- Non-vacuous instantiation of `minimum_call` on the fixture tree. -/
theorem fixture_minimum_call :
    ∃ (z : Data 32) (n : ℕ), n + 1 ≤ 29 ∧
      WordRAM.Exec 8 program ((caller 0).set tag 5) z n ∧
      z.Bounded 8 ∧ Rep fixtureTree 8 z.mem ∧
      z.regs root = 8 ∧ z.regs stackBase = (caller 0).regs stackBase ∧
      z.regs found = 1 ∧
      (if z.regs found = 0 then none else some (z.regs out)) = some 0 ∧
      z.mem = poisonedMemory :=
  minimum_call (d := 1) (w := 8) (base := 8)
    (bounded_set (caller_bounded 0 (by decide)) tag (by decide))
    fixture_represented (by decide) rfl rfl

/-- Initial state for depth-0 initialization at base 8 on hostile nonzero memory (`173`). -/
private def initStart0 : Data 32 where
  regs i := if i = root then 8 else if i = depth then 0 else 173
  mem _ := 173

/-- Concrete evaluation of `initProgram` from nonzero memory (`173`) at depth `0`, checking that
`out = 13` (`base + span 0`), stale extrema (`mem 9`, `mem 10`) remain `173`, and memory outside
`[8, 17)` (`mem 7`, `mem 17`) remains `173`. -/
private def initZeroCheck : Option (ℕ × Bool) := do
  let (s0, _) ← initProgram.eval 8 10 initStart0
  let ok := s0.mem 8 == 0 && s0.mem 9 == 173 && s0.mem 10 == 173 &&
    s0.mem 11 == 0 && s0.mem 12 == 0 && s0.mem 7 == 173 && s0.mem 17 == 173
  pure (s0.regs out, ok)

/-- Concrete evaluation of native `insert 3` at depth `1` on `staleEmptyMemory` (with nonzero stale
extrema and `173` outside), checking that the root header becomes `(1, 3, 3)` and outside memory
remains `173`. -/
private def insertStaleCheck : Option Bool := do
  let s0 : Data 32 := ⟨(caller 0).regs, staleEmptyMemory⟩
  let (s1, _) ← program.eval 8 3 ((s0.set tag 0).set arg 3)
  pure (s1.mem 8 == 1 && s1.mem 9 == 3 && s1.mem 10 == 3 && s1.mem 7 == 173 && s1.mem 28 == 173)

/-- Native strict-successor query on the represented `fixtureTree` (`{0, 1, 3}`), covering
in-cluster successor (`0 ↦ some 1`), summary-backed cross-cluster successor (`1 ↦ some 3`),
gap successor (`2 ↦ some 3`), maximum (`3 ↦ none`), and out-of-universe query (`255 ↦ none`). -/
private def askFixtureSuccessor (q : ℕ) : Option (Option ℕ × Bool) := do
  let (r, _) ← program.eval 8 3 (((caller q).set stackBase 28).set tag 2)
  let ans := if r.regs found = 0 then none else some (r.regs out)
  pure (ans, r.mem 7 == 173 && r.mem 32 == 0)

/-- Native strict-predecessor query on `fixtureTree` (`{0, 1, 3}`), covering `q ≤ mn`
(`0 ↦ none`), fallback to excluded root minimum (`1 ↦ some 0`), cross-cluster summary predecessor
(`2 ↦ some 1`, `3 ↦ some 1`), `mx < q` (`4 ↦ some 3`), and out-of-universe (`255 ↦ some 3`). -/
private def askFixturePredecessor (q : ℕ) : Option (Option ℕ × Bool) := do
  let (r, _) ← program.eval 8 3 (((caller q).set stackBase 28).set tag 4)
  let ans := if r.regs found = 0 then none else some (r.regs out)
  pure (ans, r.mem 7 == 173 && r.mem 32 == 0)

/-- In-cluster predecessor (`{0, 1, 2, 3}` → `predecessor 3 = some 2`) and deleting the maximum
while its cluster stays nonempty (`erase 3` updates `mx := 2` without touching `summary`). -/
private def inClusterPredAndEraseMax : Option (Option ℕ × Option ℕ × Bool) := do
  let s0 := ((caller 2).set stackBase 28).set tag 0
  let (s1, _) ← program.eval 8 3 s0
  let (p1, _) ← program.eval 8 3 ((s1.set arg 3).set tag 4)
  let a1 := if p1.regs found = 0 then none else some (p1.regs out)
  let (s2, _) ← program.eval 8 3 ((p1.set arg 3).set tag 3)
  let (p2, _) ← program.eval 8 3 ((s2.set arg 3).set tag 4)
  let a2 := if p2.regs found = 0 then none else some (p2.regs out)
  pure (a1, a2, p2.mem 10 == 2 && p2.mem 7 == 173 && p2.mem 32 == 0)

/-- Deleting an absent key (`2`), an out-of-range key (`255`), and the minimum (`0`, promoting `1`
from cluster `0` and clearing singleton cluster `0`) on `fixtureTree` (`{0, 1, 3}`). -/
private def eraseAbsentAndMin : Option (Option ℕ × Option ℕ × Bool) := do
  let s0 := ((caller 2).set stackBase 28).set tag 3
  let (s1, _) ← program.eval 8 3 s0
  let (s2, _) ← program.eval 8 3 (s1.set arg 255)
  let (s3, _) ← program.eval 8 3 (s2.set arg 0)
  let (rm, _) ← program.eval 8 3 (s3.set tag 5)
  let am := if rm.regs found = 0 then none else some (rm.regs out)
  let (rp, _) ← program.eval 8 3 ((rm.set arg 1).set tag 4)
  let ap := if rp.regs found = 0 then none else some (rp.regs out)
  pure (am, ap, rp.mem 9 == 1 && rp.mem 10 == 3 && rp.mem 7 == 173 && rp.mem 32 == 0)

/-- Deleting down to a singleton (`erase 0`, `erase 3` → summary empties so `mx` falls back to `1`)
and then deleting the last remaining element (`erase 1` clears `present := 0`, followed by a no-op
`erase 1` on the empty tree). -/
private def eraseToEmpty : Option (Option ℕ × Option ℕ × Bool) := do
  let s0 := ((caller 0).set stackBase 28).set tag 3
  let (s1, _) ← program.eval 8 3 s0
  let (s2, _) ← program.eval 8 3 (s1.set arg 3)
  let (rp, _) ← program.eval 8 3 ((s2.set arg 2).set tag 4)
  let a_single := if rp.regs found = 0 then none else some (rp.regs out)
  let (s3, _) ← program.eval 8 3 ((rp.set arg 1).set tag 3)
  let (rm, _) ← program.eval 8 3 (s3.set tag 5)
  let a_empty := if rm.regs found = 0 then none else some (rm.regs out)
  let (s4, _) ← program.eval 8 3 ((rm.set arg 1).set tag 3)
  pure (a_single, a_empty, s4.mem 8 == 0 && s4.mem 7 == 173 && s4.mem 32 == 0)

/-- Native `minimum` and `predecessor` on `staleEmptyMemory` return `none` (`found = 0`). -/
private def emptyMinPredCheck : Option (Option ℕ × Option ℕ) := do
  let s0 : Data 32 := ⟨((caller 255).set stackBase 28).regs, staleEmptyMemory⟩
  let (rm, _) ← program.eval 8 3 (s0.set tag 5)
  let am := if rm.regs found = 0 then none else some (rm.regs out)
  let (rp, _) ← program.eval 8 3 (rm.set tag 4)
  let ap := if rp.regs found = 0 then none else some (rp.regs out)
  pure (am, ap)

example :
    initZeroCheck = some (13, true) ∧
    insertStaleCheck = some true ∧
    askFixtureSuccessor 0 = some (some 1, true) ∧
    askFixtureSuccessor 1 = some (some 3, true) ∧
    askFixtureSuccessor 2 = some (some 3, true) ∧
    askFixtureSuccessor 3 = some (none, true) ∧
    askFixtureSuccessor 255 = some (none, true) ∧
    askFixturePredecessor 0 = some (none, true) ∧
    askFixturePredecessor 1 = some (some 0, true) ∧
    askFixturePredecessor 2 = some (some 1, true) ∧
    askFixturePredecessor 3 = some (some 1, true) ∧
    askFixturePredecessor 4 = some (some 3, true) ∧
    askFixturePredecessor 255 = some (some 3, true) ∧
    emptyMinPredCheck = some (none, none) := by
  decide

example :
    inClusterPredAndEraseMax = some (some 2, some 2, true) ∧
    eraseAbsentAndMin = some (some 1, none, true) ∧
    eraseToEmpty = some (some 1, none, true) := by
  decide +kernel

/-- Adaptive client exercising all six operations (`insert`, `member`, `minimum`, `successor`,
`predecessor`, `erase`) on `spec 1 8`. -/
def sampleAdaptiveClient : (spec 1 8).Client (Option ℕ) :=
  .liftBind (.insert 1) fun _ =>
    .liftBind (.insert 3) fun _ =>
      .liftBind (.successor 0) fun s0 =>
        let nextKey := match s0 with
          | some 1 => 2
          | _ => 0
        .liftBind (.insert nextKey) fun _ =>
          .liftBind .minimum fun m =>
            .liftBind (.erase (m.getD 0)) fun _ =>
              .liftBind (.predecessor 3) fun p3 =>
                .pure p3

/-- Non-vacuous instantiation of `run_initialized` combining `initProgram` with the adaptive
six-operation client `sampleAdaptiveClient` on hostile initial memory. -/
theorem sampleAdaptiveClient_run_initialized :
    ∃ x₀ n_init y traces,
      n_init + 1 ≤ 205 ∧
      WordRAM.Exec 8 initProgram initStart x₀ n_init ∧
      SetRep 1 8 28 8 (∅ : Finset ℕ) x₀ ∧
      DataStructure.Executes ((dynamicProgram 1 8).ExecOp 8) sampleAdaptiveClient x₀
        ((spec 1 8).clientResult (∅ : Finset ℕ) sampleAdaptiveClient) y traces ∧
      SetRep 1 8 28 8 ((spec 1 8).clientState (∅ : Finset ℕ) sampleAdaptiveClient) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((spec 1 8).clientHistory (∅ : Finset ℕ) sampleAdaptiveClient).length * 179 ∧
      (∀ j, j < 8 ∨ 36 ≤ j → y.mem j = initStart.mem j) :=
  run_initialized (d := 1) (w := 8) (base := 8)
    initStart_bounded (by decide) rfl rfl sampleAdaptiveClient
    (by
      dsimp only [spec, DataStructure.StateTransitionSpec.clientHistory,
        DataStructure.StateTransitionSpec.runClient,
        DataStructure.StateTransitionSpec.ValidHistory,
        sampleAdaptiveClient, OrderedSet.least, OrderedSet.successor, OrderedSet.predecessor,
        OrderedSet.greatest]
      refine ⟨by decide, by decide, ?_, by decide, trivial, ?_, ?_, trivial⟩
      · change 0 < 2 ^ 8; decide
      · change (OrderedSet.least {2, 1, 3}).getD 0 < 2 ^ 8; decide
      · change 3 < 2 ^ 8; decide)

/-- Actual native dynamic calls share the canonical flag/payload bank across `member`, `successor`,
and `predecessor`. -/
example :
    (do
      let P := dynamicProgram 1 8
      let s0 := (caller 1).set stackBase 28
      let (a, present, _) ← P.eval 8 4 (.member 1) s0
      let (b, next, _) ← P.eval 8 4 (.successor (if present then 1 else 0)) a
      let (_, prev, _) ← P.eval 8 4 (.predecessor 3) b
      pure (present, next, prev)) = some (true, some 3, some 1) := by
  decide +kernel

/-- Actual native dynamic calls chain `erase`, `minimum`, and out-of-universe `member`. -/
example :
    (do
      let P := dynamicProgram 1 8
      let s0 := (caller 1).set stackBase 28
      let (a, _, _) ← P.eval 8 4 (.erase 0) s0
      let (b, mn, _) ← P.eval 8 4 .minimum a
      let (_, absent, _) ← P.eval 8 4 (.member 4) b
      pure (mn, absent)) = some (some 1, false) := by
  decide +kernel

/-- The native Boolean parser rejects a noncanonical flag. -/
example : (dynamicProgram 1 8).decode (.member 0) (fun _ => 7) = none := by
  decide

/-! ## Shared `OrderedSet.spec` Word-RAM and Cell-Probe bridge tests -/

/-- Adaptive `OrderedSet.spec (Fin 4)` client inserting two keys and running the shared
`OrderedSet.extractMin` client. -/
def orderedSetExtractClient :
    (OrderedSet.spec (Fin (universeSize 1))).Client (Option (Fin (universeSize 1))) := do
  let _ ← PFunctor.FreeM.lift (P := (OrderedSet.spec (Fin (universeSize 1))).signature)
    (.insert ⟨3, by decide⟩)
  let _ ← PFunctor.FreeM.lift (P := (OrderedSet.spec (Fin (universeSize 1))).signature)
    (.insert ⟨1, by decide⟩)
  OrderedSet.extractMin

/-- Non-vacuous instantiation of `orderedSetImpl` / `orderedSetCertificate` on the shared
`OrderedSet.extractMin` adaptive client at `d = 1, w = 8, base = 8`. -/
theorem orderedSet_extractMin_wordRAM :
    ∃ x₀ n_init y traces,
      n_init + 1 ≤ 205 ∧
      WordRAM.Exec 8 initProgram initStart x₀ n_init ∧
      DataStructure.Executes
        (((orderedSetImpl (d := 1) (w := 8) (base := 8) (by decide)).toDynamicProgram
          (orderedSetRecoding (by decide))).ExecOp 8)
        orderedSetExtractClient x₀ (some ⟨1, by decide⟩) y traces ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤ 4 * 179 := by
  have ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
  obtain ⟨x₀, n_init, hn, he_init, hbdd, hrep, hr, hstk, _, _⟩ :=
    init_call (d := 1) (w := 8) (base := 8) initStart_bounded ha rfl rfl
  have hx₀ : (orderedSetCertificate ha).rep ∅ x₀ :=
    ⟨hbdd, hr, hstk, Tree.empty 1, Tree.valid_empty 1, Tree.finElements_empty 1, hrep⟩
  have hv_all := (OrderedSet.spec (Fin (universeSize 1))).validHistory_of_forall_valid
    (fun _ _ => trivial) ∅
    ((OrderedSet.spec (Fin (universeSize 1))).clientHistory ∅ orderedSetExtractClient)
  obtain ⟨y, traces, he, _, hcost⟩ :=
    (orderedSetCertificate ha).run_client_const (orderedSet_instruction_bound ha)
      orderedSetExtractClient hx₀ hv_all
  have hres : (OrderedSet.spec (Fin (universeSize 1))).clientResult ∅ orderedSetExtractClient =
      some ⟨1, by decide⟩ := by
    decide
  have hlen :
      ((OrderedSet.spec (Fin (universeSize 1))).clientHistory ∅ orderedSetExtractClient).length =
        4 := by
    decide
  rw [hres] at he
  rw [hlen] at hcost
  exact ⟨x₀, n_init, y, traces, hn, he_init, he, hcost⟩

/-- Non-vacuous instantiation of the six-operation cell-probe bridge (`cellProbe_seq_spec` and
`cellProbe_simInit_spec`) at `d = 1, w = 8, base = 8` (`30` cells of `8` bits, `≤ 181` probes/op).
-/
theorem fixture_cellProbe_sixOp :
    let ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
    let ops : List Operation :=
      [.insert 3, .insert 1, .minimum, .predecessor 3, .erase 1, .successor 0]
    ((cellProbe ha).1.runSeq ops).1 = ((spec 1 8).run ∅ ops).2 ∧
    (cellProbe ha).1.seqProbes ops ≤ 6 * 181 ∧
    ((stateTransitionImpl ha).simInit (mkInitData 8 1)).probes (fun _ => 0) ≤ 235 := by
  have ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
  let ops : List Operation :=
    [.insert 3, .insert 1, .minimum, .predecessor 3, .erase 1, .successor 0]
  have hv : (spec 1 8).ValidHistory ∅ ops := by
    dsimp only [ops, spec, DataStructure.StateTransitionSpec.ValidHistory]
    refine ⟨by decide, by decide, trivial, ?_, ?_, ?_, trivial⟩
    · change 3 < 2 ^ 8; decide
    · change 1 < 2 ^ 8; decide
    · change 0 < 2 ^ 8; decide
  obtain ⟨htr, hpr⟩ := cellProbe_seq_spec ha ops hv
  obtain ⟨_, hinit⟩ := cellProbe_simInit_spec ha
  exact ⟨htr, hpr, hinit⟩

/-- Non-vacuous instantiation of the `OrderedSet.spec (Fin 4)` cell-probe bridge
(`orderedSetCellProbe_client_spec`, `orderedSetCellProbe_simInit_spec`, and
`orderedSetCellProbeWide`) on `orderedSetExtractClient`. -/
theorem fixture_orderedSet_cellProbe :
    let ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
    (∃ m' traces,
      DataStructure.Executes (DataStructure.CellProbe.ExecOp (orderedSetCellProbe ha).1)
        orderedSetExtractClient (orderedSetCellProbe ha).1.init (some ⟨1, by decide⟩) m' traces ∧
      DataStructure.total DataStructure.CellProbe.OperationTrace.probes traces ≤ 4 * 181) ∧
    ((orderedSetImpl ha).simInit (mkInitData 8 1)).probes (fun _ => 0) ≤ 235 ∧
    (∀ s o, (orderedSetCellProbeWide ha).2.val.charge s o = 179) := by
  have ha : Fits 8 (8 + span 1 + 4 * (1 + 1)) := by decide
  obtain ⟨m', traces, he, _, hpr⟩ :=
    orderedSetCellProbe_client_spec ha orderedSetExtractClient
  have hres : (OrderedSet.spec (Fin (universeSize 1))).clientResult ∅ orderedSetExtractClient =
      some ⟨1, by decide⟩ := by
    decide
  have hlen :
      ((OrderedSet.spec (Fin (universeSize 1))).clientHistory ∅ orderedSetExtractClient).length =
        4 := by
    decide
  rw [hres] at he
  rw [hlen] at hpr
  exact ⟨⟨m', traces, he, hpr⟩, (orderedSetCellProbe_simInit_spec ha).2,
    (orderedSetCellProbeWide ha).2.property.2⟩

end CslibFrontierTests.VanEmdeBoasRAM
