/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Prefixes
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
public import CslibFrontier.Computability.GenericRAM.Signed.Fits -- shake: keep
public import CslibFrontier.Computability.WordRAM.WordStack
public import CslibFrontier.Foundations.Data.Int.Order
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.WramOmega

/-!
# Native sparse box-query programs, memory invariants, and table preparation

Defines the signed magnitude envelope, the fixed 64-register sparse box-query controller
programs (`push`, `pop`, `expand`, `leaf`, `queryProgram`, `prepare`, `program`), register
parameter invariants, five-word native stack memory (`StackMemory`), constructed-table
`Readback`, initialized query input layout, and `exec_prepare`.

## Main definitions

* `BoxQuery.magnitudeBound`: signed magnitude envelope covering all query sums.
* `BoxQuery.queryProgram`: reusable native sparse box-query routine over a built table.
* `BoxQuery.prepare`: input adaptation and shared box-table construction routine.
* `BoxQuery.Readback`: pure memory readback of the source arrays, directory, and value table.

## Main results

* `BoxQuery.exec_push`: writes one five-word prefix task onto the native stack.
* `BoxQuery.StackMemory.exec_pop`: pops one prefix task while preserving below-top stack memory.
* `BoxQuery.exec_loadInput`: reads query headers and computes array and directory bases.
* `BoxQuery.exec_prepare`: builds the shared directory and compact table from original inputs.

## References

This worklist implementation is original. It realizes the finite query expression of
[AlmanWilliams2026, Section 4.2] using the existing boxes and native term numbering;
it does not copy the primary source's bounded-nine-string successor or trie machine.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery

section

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Every query summand obeys the original full-depth box magnitude envelope. -/
theorem natAbs_leafQueryValue_le {L A B : ℕ} (m t : ℕ) (η : OutStr L)
    (a b : Leaf L → ℤ) (ha : ∀ τ, (a τ).natAbs ≤ A)
    (hb : ∀ τ, (b τ).natAbs ≤ B) (τ : Leaf L) :
    (leafQueryValue m t η a b τ).natAbs ≤ 10 ^ L * (A * B) := by
  unfold leafQueryValue
  split
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (ha τ) (hb τ)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · unfold BoxTable.slotValue
    have he : BoxTable.recordStars L (BoxTable.cubeSlot (starBelow η τ)) ≤ L := by
      rw [BoxTable.cubeSlot, BoxTable.recordStars_slot]
      exact (card_le_univ _).trans_eq (by simp)
    exact (BoxTable.natAbs_boxValue_le a b ha hb _ _).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))

/-- Bound the sum over any finite collection, without a sign or cancellation assumption. -/
theorem natAbs_sum_leafQueryValue_le {L A B : ℕ} (m t : ℕ) (η : OutStr L)
    (a b : Leaf L → ℤ) (ha : ∀ τ, (a τ).natAbs ≤ A)
    (hb : ∀ τ, (b τ).natAbs ≤ B) (S : Finset (Leaf L)) :
    (∑ τ ∈ S, leafQueryValue m t η a b τ).natAbs ≤ S.card * (10 ^ L * (A * B)) := by
  calc
    _ ≤ ∑ τ ∈ S, (leafQueryValue m t η a b τ).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _τ ∈ S, 10 ^ L * (A * B) :=
      sum_le_sum fun τ _ => natAbs_leafQueryValue_le m t η a b ha hb τ
    _ = _ := by simp

/-- Any partial finite query set has a bound depending only on the original input arrays. -/
theorem natAbs_sum_querySubset_le {L m A B : ℕ} (t : ℕ) (η : OutStr L)
    (hη : (innerSetO η).card = m) (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (S : Finset (Leaf L)) (hS : S ⊆ queryLeaves m t η) :
    (∑ τ ∈ S, leafQueryValue m t η a b τ).natAbs ≤ 10 ^ (2 * L) * (A * B) := by
  have hc := (card_le_card hS).trans (card_queryLeaves_le_span t η hη)
  calc
    _ ≤ S.card * (10 ^ L * (A * B)) := natAbs_sum_leafQueryValue_le m t η a b ha hb S
    _ ≤ 10 ^ L * (10 ^ L * (A * B)) := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [show 2 * L = L + L by omega, pow_add]; ring

/-- The same envelope covers every prefix of any visited list with at most one span of entries.
The native worklist proves the length bound; no intermediate sum fit is supplied. -/
theorem natAbs_sum_take_leafQueryValue_le {L A B : ℕ} (m t : ℕ) (η : OutStr L)
    (a b : Leaf L → ℤ) (ha : ∀ τ, (a τ).natAbs ≤ A)
    (hb : ∀ τ, (b τ).natAbs ≤ B) (xs : List (Leaf L)) (hx : xs.length ≤ 10 ^ L) (k : ℕ) :
    ((xs.map (leafQueryValue m t η a b)).take k).sum.natAbs ≤ 10 ^ (2 * L) * (A * B) := by
  have hterms : ∀ z ∈ xs.map (leafQueryValue m t η a b), z.natAbs ≤ 10 ^ L * (A * B) := by
    intro z hz
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hz
    exact natAbs_leafQueryValue_le m t η a b ha hb τ
  have hlen : (xs.map (leafQueryValue m t η a b)).length ≤ 10 ^ L := by
    simpa only [List.length_map] using hx
  calc
    _ ≤ 10 ^ L * (10 ^ L * (A * B)) :=
      List.natAbs_sum_take_le_of_length_le hlen hterms k
    _ = _ := by rw [show 2 * L = L + L by omega, pow_add]; ring

/-- Include each operand separately, even if the other input is zero. -/
@[expose] def magnitudeBound (L A B : ℕ) : ℕ := A + B + 10 ^ (2 * L) * (A * B)

end

section

open Cslib.WordRAM

/-- The same fixed bank as the shared box-table constructor. -/
abbrev registers : ℕ := BoxTable.registers

namespace Reg

/-- Original output code in the existing least-significant-first numbering. -/
abbrev query : Fin registers := 48
/-- Computed work-stack base, after the retained compact table. -/
abbrev stack : Fin registers := 49
/-- Number of occupied native stack records. -/
abbrev top : Fin registers := 50
/-- Current stack-record address. -/
abbrev cursor : Fin registers := 51
/-- Depth of the popped prefix, incremented before producing children. -/
abbrev depth : Fin registers := 52
/-- Existing native decimal index of the popped prefix. -/
abbrev code : Fin registers := 53
/-- Number of indexed inner terms already chosen. -/
abbrev used : Fin registers := 54
/-- Initial inner P0 count, the canonical box's eventual star count. -/
abbrev stars : Fin registers := 55
/-- Power of ten at the popped prefix's depth. -/
abbrev power : Fin registers := 56
/-- Current output digit, before fixed finite child dispatch. -/
abbrev digit : Fin registers := 57
/-- Completed child decimal prefix. -/
abbrev childCode : Fin registers := 58
/-- Child's indexed-inner count. -/
abbrev childUsed : Fin registers := 59
/-- Child's initial-P0 count. -/
abbrev childStars : Fin registers := 60
/-- Arithmetic temporary outside the signed workspace. -/
abbrev temporary : Fin registers := 61
/-- Canonical signed query accumulator and returned result. -/
abbrev answer : Fin registers := 62
/-- Native stack record width, reusing a finished table-stage temporary. -/
abbrev five : Fin registers := 36
/-- Child power, reusing the finished table-stage stride register. -/
abbrev childPower : Fin registers := 28

end Reg

open Reg

/-- Source field registers of `push`. -/
abbrev pushFields : Fin 5 → Fin registers :=
  ![Reg.depth, Reg.childCode, Reg.childUsed, Reg.childStars, Reg.childPower]

/-- Target field registers of `pop`. -/
abbrev popFields : Fin 5 → Fin registers :=
  ![Reg.depth, Reg.code, Reg.used, Reg.stars, Reg.power]

/-- Store every word of one newly occupied stack record before it can be read. -/
@[expose] def push : Code .standard registers :=
  WordStack.push stack top cursor five BoxTable.Reg.one pushFields

/-- Pop and read one actual complete five-word task. -/
@[expose] def pop : Code .standard registers :=
  WordStack.pop stack top cursor five BoxTable.Reg.one popFields

/-- One fixed indexed term; code generation unrolls nine terms, not the input depth. -/
@[expose] def indexedSetup (d : Fin 9) : Code .standard registers := ram[
  temporary ← #d.val; temporary ← temporary * power;
  childCode ← code + temporary; childUsed ← used + BoxTable.Reg.one;
  childStars ← stars ]

/-- Compute and store one indexed child. -/
@[expose] def indexedChild (d : Fin 9) : Code .standard registers :=
  .seq (indexedSetup d) push

/-- Fixed finite dispatch, preserving the genuine constant register count. -/
@[expose] def indexedChildren : List (Fin 9) → Code .standard registers
  | [] => ram[ temporary ← temporary ]
  | d :: ds => .seq (indexedChild d) (indexedChildren ds)

/-- Indexed children are pushed in reverse order, so P0 then digits zero through eight pop first. -/
@[expose] def nineChildren : Code .standard registers :=
  indexedChildren (List.ofFn fun i : Fin 9 => ⟨8 - i.val, by omega⟩)

/-- Compute the P0 child and its exact initial-P0 count. -/
@[expose] def p0Setup : Code .standard registers := ram[
  temporary ← BoxTable.Reg.nine * power; childCode ← code + temporary;
  childUsed ← used;
  if used = BoxTable.Reg.nil then [ childStars ← stars + BoxTable.Reg.one ]
  else [ childStars ← stars ] ]

/-- P0 is the final pushed child and the first visited one. -/
@[expose] def p0Child : Code .standard registers := .seq p0Setup push

/-- Compute the only child at an outer output coordinate. -/
@[expose] def privateSetup : Code .standard registers := ram[
  temporary ← digit * power; childCode ← code + temporary;
  childUsed ← used; childStars ← stars ]

/-- Fixed outer terms introduce no additional query branching. -/
@[expose] def privateChild : Code .standard registers := .seq privateSetup push

/-- Decode the real next output digit and calculate the child depth and power once. -/
@[expose] def expandSetup : Code .standard registers := ram[
  digit ← query / power; digit ← digit % BoxTable.Reg.ten;
  depth ← depth + BoxTable.Reg.one; childPower ← power * BoxTable.Reg.ten ]

/-- Branch only on the original output digit and already used non-P0 inner count. -/
@[expose] def expand : Code .standard registers := .seq expandSetup (ram[
  if digit = BoxTable.Reg.nine then [
    if used < BoxTable.Reg.threshold then [ ⟪nineChildren⟫ ]
    else [ temporary ← temporary ];
    ⟪p0Child⟫ ]
  else [ ⟪privateChild⟫ ] ])

/-- Load and multiply the actual low-order leaf entries. -/
@[expose] def lowProduct : Code .standard registers :=
  .seq (ram[ BoxTable.Reg.completion ← code ]) BoxTable.leafProduct

/-- Deliver the real leaf product as the right signed addend. -/
@[expose] def lowAddend : Code .standard registers :=
  .seq lowProduct (ram[ Signed.right ← BoxTable.Reg.accumulator ])

/-- Compute the canonical box key, actual directory rank, and stored signed addend. -/
@[expose] def boxAddend : Code .standard registers := ram[
  temporary ← stars * BoxTable.Reg.span; temporary ← temporary + code;
  BoxTable.Reg.address ← BoxTable.Reg.directory + temporary;
  BoxTable.Reg.childRank ← *BoxTable.Reg.address;
  BoxTable.Reg.childRank ← BoxTable.Reg.childRank - BoxTable.Reg.one;
  BoxTable.Reg.address ← BoxTable.Reg.values + BoxTable.Reg.childRank;
  Signed.right ← *BoxTable.Reg.address ]

/-- Add one real low product or stored box value to the canonical signed accumulator. -/
@[expose] def addAnswer : Code .standard registers :=
  .seq (ram[ Signed.left ← answer ]) (.seq Signed.add (ram[ answer ← Signed.result ]))

/-- Low-order leaves multiply; exact-threshold leaves use one canonical stored box. -/
@[expose] def leaf : Code .standard registers :=
  .seq (.branch (.lt used BoxTable.Reg.threshold) lowAddend boxAddend) addAnswer

/-- Pop one genuine task, then either expand it or consume its complete-leaf value. -/
@[expose] def body : Code .standard registers :=
  .seq pop (.branch (.lt depth BoxTable.Reg.levels) expand leaf)

/-- Compute the stack base and initialize all five actual root fields. -/
@[expose] def setupScalars : Code .standard registers := ram[
  five ← #5; answer ← #0;
  stack ← BoxTable.Reg.values + BoxTable.Reg.count;
  top ← #0; depth ← #0; childCode ← #0; childUsed ← #0; childStars ← #0; childPower ← #1 ]

/-- Initialize every scalar read by the stack controller, including all five root words. -/
@[expose] def setup : Code .standard registers :=
  .seq BoxTable.constants (.seq setupScalars push)

/-- Reusable query from already constructed geometry and one retained actual value table. -/
@[expose] def queryProgram : Code .standard registers :=
  .seq setup (.loop (.lt BoxTable.Reg.nil top) body)

/-- Read the ordinary depth, order/threshold headers and original output code. -/
@[expose] def inputHeaders : Code .standard registers := ram[
  BoxTable.Reg.address ← #1; BoxTable.Reg.levels ← *BoxTable.Reg.address;
  BoxTable.Reg.address ← #2; BoxTable.Reg.inner ← *BoxTable.Reg.address;
  BoxTable.Reg.address ← #3; BoxTable.Reg.threshold ← *BoxTable.Reg.address;
  BoxTable.Reg.address ← #4; query ← *BoxTable.Reg.address ]

/-- The fourth header shifts the two original arrays by one word relative to table-only input. -/
@[expose] def inputPointers : Code .standard registers := ram[
  BoxTable.Reg.arrayA ← #5; BoxTable.Reg.arrayB ← BoxTable.Reg.arrayA + BoxTable.Reg.span;
  BoxTable.Reg.directory ← BoxTable.Reg.arrayB + BoxTable.Reg.span ]

/-- Actual original-input adaptation, using the existing power code. -/
@[expose] def loadInput : Code .standard registers :=
  .seq inputHeaders (.seq BoxTable.constants
    (.seq (Power.program.rename BoxTable.powerRegisters) inputPointers))

/-- Complete original-input adaptation and actual shared geometry/value construction. -/
@[expose] def prepare : Code .standard registers :=
  .seq loadInput (.seq BoxTable.geometry BoxTable.tile)

/-- Complete constructor and one query: no supplied table, catalogue or execution certificate. -/
@[expose] def program : Code .standard registers := .seq prepare queryProgram

end

section

open Cslib.WordRAM

/-- Ordinary readonly arguments and explicitly initialized constants of a query. -/
structure Parameters (L t Q AA BB D V K F : ℕ) (x : Data registers) : Prop where
  /-- Original depth. -/
  levels : x.regs BoxTable.Reg.levels = L
  /-- Original threshold. -/
  threshold : x.regs BoxTable.Reg.threshold = t
  /-- Actual encoding-array length. -/
  span : x.regs BoxTable.Reg.span = 10 ^ L
  /-- Original output code. -/
  query : x.regs Reg.query = Q
  /-- Actual left array base. -/
  arrayA : x.regs BoxTable.Reg.arrayA = AA
  /-- Actual right array base. -/
  arrayB : x.regs BoxTable.Reg.arrayB = BB
  /-- Computed shared directory base. -/
  directory : x.regs BoxTable.Reg.directory = D
  /-- Actual compact value-table base. -/
  values : x.regs BoxTable.Reg.values = V
  /-- Computed compact box count. -/
  count : x.regs BoxTable.Reg.count = K
  /-- Actual computed stack base. -/
  stack : x.regs Reg.stack = F
  /-- Native task width. -/
  five : x.regs Reg.five = 5
  /-- Constant one. -/
  one : x.regs BoxTable.Reg.one = 1
  /-- Constant radix. -/
  ten : x.regs BoxTable.Reg.ten = 10
  /-- Native P0/inner digit. -/
  nine : x.regs BoxTable.Reg.nine = 9
  /-- Scalar zero outside signed arithmetic. -/
  nil : x.regs BoxTable.Reg.nil = 0

private def parameterRegisters : Finset (Fin registers) :=
  {BoxTable.Reg.levels, BoxTable.Reg.threshold, BoxTable.Reg.span, Reg.query,
    BoxTable.Reg.arrayA, BoxTable.Reg.arrayB, BoxTable.Reg.directory, BoxTable.Reg.values,
    BoxTable.Reg.count, Reg.stack, Reg.five, BoxTable.Reg.one, BoxTable.Reg.ten,
    BoxTable.Reg.nine, BoxTable.Reg.nil}

/-- Transport readonly parameter contents across the actual scalar register frame. -/
private theorem Parameters.of_frame {L t Q AA BB D V K F : ℕ} {x y : Data registers}
    (hx : Parameters L t Q AA BB D V K F x)
    (hf : ∀ i ∈ parameterRegisters, y.regs i = x.regs i) :
    Parameters L t Q AA BB D V K F y := by
  regs_frame

/-- One actual controller step preserves the complete original argument bank. -/
theorem Parameters.after_body {w T L t Q AA BB D V K F : ℕ} {x y : Data registers}
    (hx : Parameters L t Q AA BB D V K F x) (he : ExecWithin w body x y T) :
    Parameters L t Q AA BB D V K F y := by
  apply hx.of_frame
  intro i hi
  exact he.regs_eq (by decide +revert)

/-- Popping a task changes only its active fields and leaves the original query arguments. -/
theorem Parameters.after_pop {w T L t Q AA BB D V K F : ℕ} {x y : Data registers}
    (hx : Parameters L t Q AA BB D V K F x) (he : ExecWithin w pop x y T) :
    Parameters L t Q AA BB D V K F y := by
  apply hx.of_frame
  intro i hi
  exact he.regs_eq (by decide +revert)

/-- The five actual stores performed when appending one native task. -/
@[expose] def writeTask (F n k c u e p : ℕ) (μ : ℕ → ℕ) : ℕ → ℕ :=
  writeWords μ (F + n * 5) ![k, c, u, e, p]

/-- The new task's descriptor is exactly the five words supplied by the computed child. -/
theorem writeTask_read (F n k c u e p : ℕ) (μ : ℕ → ℕ) :
    writeTask F n k c u e p μ (F + n * 5) = k ∧
    writeTask F n k c u e p μ (F + n * 5 + 1) = c ∧
    writeTask F n k c u e p μ (F + n * 5 + 2) = u ∧
    writeTask F n k c u e p μ (F + n * 5 + 3) = e ∧
    writeTask F n k c u e p μ (F + n * 5 + 4) = p := by
  have h := Block.realizes_writeWords μ (F + n * 5) ![k, c, u, e, p]
  exact ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- All words outside the newly appended five-word record retain their old contents. -/
theorem writeTask_frame (F n k c u e p : ℕ) (μ : ℕ → ℕ) (q : ℕ)
    (hq : ¬(F + n * 5 ≤ q ∧ q < F + n * 5 + 5)) :
    writeTask F n k c u e p μ q = μ q :=
  writeWords_of_not_owns hq

/-- Registers modified by one real task push. -/
@[expose] def PushLocal (i : Fin registers) : Prop := WordStack.PushLocal Reg.top Reg.cursor i

instance (i : Fin registers) : Decidable (PushLocal i) :=
  inferInstanceAs (Decidable (WordStack.PushLocal Reg.top Reg.cursor i))

/-- A push preserves every register outside `PushLocal`. -/
theorem push_preserves (i : Fin registers) : ¬PushLocal i → push.Preserves i :=
  WordStack.push_preserves Reg.stack Reg.top Reg.cursor Reg.five BoxTable.Reg.one pushFields

/-- Store and append one complete task within twelve native instructions. -/
theorem exec_push {w F n k c u e p : ℕ} (x : Data registers)
    (hF : x.regs Reg.stack = F) (hn : x.regs Reg.top = n)
    (hk : x.regs Reg.depth = k) (hc : x.regs Reg.childCode = c)
    (hu : x.regs Reg.childUsed = u) (he : x.regs Reg.childStars = e)
    (hp : x.regs Reg.childPower = p) (h5 : x.regs Reg.five = 5)
    (h1 : x.regs BoxTable.Reg.one = 1) (hfit : Fits w (F + 5 * (n + 1) + 8)) :
    ∃ y, ExecWithin w push x y 12 ∧ y.regs Reg.top = n + 1 ∧
      y.mem = writeTask F n k c u e p x.mem ∧
      (∀ i, ¬PushLocal i → y.regs i = x.regs i) := by
  obtain ⟨y, hy, hytop, hymem, _, hyregs⟩ :=
    WordStack.pushWords_exec Reg.stack Reg.top Reg.cursor Reg.five BoxTable.Reg.one pushFields x
      (by decide) (by decide) (by decide) (by decide) hF hn h5 h1 (hfit.of_le (by omega))
  have hwords : (fun i => x.regs (pushFields i)) = ![k, c, u, e, p] := by
    funext ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | _ | _
    exacts [hk, hc, hu, he, hp, by omega]
  rw [hwords] at hymem
  exact ⟨y, hy.within, hytop, hymem, hyregs⟩

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Five-word flat memory specification of one pending prefix `xs : List Term` under `η`. -/
abbrev prefixTaskSpec {L : ℕ} (η : OutStr L) : RecordSpec (List Term) 5 where
  toWords xs := ![xs.length, prefixCode xs, usedFrom η 0 xs, starsFrom η 0 xs, 10 ^ xs.length]

/-- Pending logical prefixes in top-first order, with no initial-zero-memory premise. -/
abbrev StackMemory {L : ℕ} (η : OutStr L) (F : ℕ) :
    List (List Term) → (ℕ → ℕ) → Prop :=
  WordStack.Holds (prefixTaskSpec η) F

/-- Changes outside the occupied stack prefix preserve every pending task. -/
theorem StackMemory.transport {L F : ℕ} {η : OutStr L} {tasks : List (List Term)}
    {μ ν : ℕ → ℕ} (h : StackMemory η F tasks μ)
    (hf : ∀ q, F ≤ q → q < F + 5 * tasks.length → ν q = μ q) :
    StackMemory η F tasks ν :=
  h.frame fun q hq hq' => hf q hq (by omega)

/-- Appending the actual five computed fields prepends precisely that logical task. -/
theorem StackMemory.push {L F : ℕ} {η : OutStr L} {tasks : List (List Term)}
    {μ : ℕ → ℕ} (h : StackMemory η F tasks μ) (xs : List Term) :
    StackMemory η F (xs :: tasks)
      (writeTask F tasks.length xs.length (prefixCode xs) (usedFrom η 0 xs)
        (starsFrom η 0 xs) (10 ^ xs.length) μ) :=
  h.push_write xs

/-- Registers modified while popping a five-word prefix task. -/
@[expose] def PopLocal (i : Fin registers) : Prop :=
  WordStack.PopLocal Reg.top Reg.cursor popFields i

instance (i : Fin registers) : Decidable (PopLocal i) :=
  inferInstanceAs (Decidable (WordStack.PopLocal Reg.top Reg.cursor popFields i))

/-- Pop the occupied top prefix task `xs` from `StackMemory η F (xs :: rest)` in twelve
native instructions, loading its five scalar fields and preserving the remaining stack `rest`. -/
theorem StackMemory.exec_pop {w L F : ℕ} {η : OutStr L} {xs : List Term}
    {rest : List (List Term)} {x : Data registers}
    (hstack : StackMemory η F (xs :: rest) x.mem)
    (hF : x.regs Reg.stack = F) (hn : x.regs Reg.top = rest.length + 1)
    (h5 : x.regs Reg.five = 5) (h1 : x.regs BoxTable.Reg.one = 1)
    (hfit : Fits w (F + 5 * (rest.length + 1) + 8)) :
    ∃ y, ExecWithin w pop x y 12 ∧ y.regs Reg.top = rest.length ∧
      StackMemory η F rest y.mem ∧
      y.regs Reg.depth = xs.length ∧ y.regs Reg.code = prefixCode xs ∧
      y.regs Reg.used = usedFrom η 0 xs ∧ y.regs Reg.stars = starsFrom η 0 xs ∧
      y.regs Reg.power = 10 ^ xs.length ∧ y.mem = x.mem ∧
      (∀ i, ¬PopLocal i → y.regs i = x.regs i) := by
  obtain ⟨y, hy, hytop, hystack, hyfields, hymem, hyregs⟩ :=
    WordStack.pop_exec (prefixTaskSpec η) Reg.stack Reg.top Reg.cursor Reg.five BoxTable.Reg.one
      popFields rest xs x
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      hF hn h5 h1 hstack (hfit.of_le (by omega))
  exact ⟨y, hy.within, hytop, hystack,
    hyfields 0, hyfields 1, hyfields 2, hyfields 3, hyfields 4, hymem, hyregs⟩

/-- Actual source-array and compact-table words consumed by the reusable native query. -/
structure Readback {L : ℕ} (m t D V AA BB : ℕ) (a b : Leaf L → ℤ) (μ : ℕ → ℕ) : Prop where
  /-- The original left encoding words. -/
  left : ∀ i : Fin (10 ^ L), μ (AA + i.val) = Signed.encode (a (BoxTable.leafAt i))
  /-- The original right encoding words. -/
  right : ∀ i : Fin (10 ^ L), μ (BB + i.val) = Signed.encode (b (BoxTable.leafAt i))
  /-- Every actually computed directory word, including zero invalid entries. -/
  directory : ∀ s < (m - t + 1) * 10 ^ L, μ (D + s) = BoxTable.directoryWord L (m - t) s
  /-- Every compact signed value written by the actual table routine. -/
  values : ∀ s < (m - t + 1) * 10 ^ L, BoxTable.Eligible L (m - t) s →
    μ (V + Nat.count (BoxTable.Eligible L (m - t)) s) = Signed.encode (BoxTable.slotValue a b s)

/-- Native scratch writes above the protected ranges preserve actual table/source readback. -/
theorem Readback.transport {L m t D V AA BB F : ℕ} {a b : Leaf L → ℤ}
    {μ ν : ℕ → ℕ} (h : Readback m t D V AA BB a b μ)
    (hA : AA + 10 ^ L ≤ F) (hB : BB + 10 ^ L ≤ F)
    (hD : D + (m - t + 1) * 10 ^ L ≤ F) (hV : V + (boxes L m t).card ≤ F)
    (hf : ∀ q < F, ν q = μ q) : Readback m t D V AA BB a b ν := by
  refine ⟨fun i => (hf _ (by have := i.isLt; omega)).trans (h.left i),
    fun i => (hf _ (by have := i.isLt; omega)).trans (h.right i),
    fun s hs => (hf _ (by omega)).trans (h.directory s hs), fun s hs hv => ?_⟩
  have hr := BoxTable.count_lt_card_boxes hs hv
  exact (hf _ (by omega)).trans (h.values s hs hv)

/-- A valid canonical key has a positive actual directory rank and exact signed stored value. -/
theorem Readback.key {L m t D V AA BB : ℕ} {a b : Leaf L → ℤ} {μ : ℕ → ℕ}
    (h : Readback m t D V AA BB a b μ) (π : Cube L) (hπ : IsBox m t π) :
    let s := BoxTable.cubeSlot π
    let r := Nat.count (BoxTable.Eligible L (m - t)) s
    s < (m - t + 1) * 10 ^ L ∧ r < (boxes L m t).card ∧
      μ (D + s) = r + 1 ∧ μ (V + r) = Signed.encode
        (boxValue a b π.starLevels.card π) := by
  let s := BoxTable.cubeSlot π
  have hs : s < (m - t + 1) * 10 ^ L := BoxTable.cubeSlot_lt hπ
  have hv : BoxTable.Eligible L (m - t) s := BoxTable.eligible_cubeSlot hπ
  have hr := BoxTable.count_lt_card_boxes hs hv
  refine ⟨hs, hr, ?_, ?_⟩
  · rw [h.directory s hs, BoxTable.directoryWord, ite_eq_left hv]
  · rw [h.values s hs hv, BoxTable.slotValue, BoxTable.slotCube_cubeSlot hπ]
    change Signed.encode (boxValue a b (BoxTable.recordStars L (BoxTable.cubeSlot π)) π) = _
    rw [BoxTable.cubeSlot, BoxTable.recordStars_slot]

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

attribute [local wram_arith] magnitudeBound

/-- Four ordinary scalar words, followed by both actual signed leaf arrays. -/
@[expose] def input (L m t : ℕ) (q : Fin (10 ^ L)) (a b : Fin (10 ^ L) → ℤ) : List ℕ :=
  [L, m, t, q.val] ++ List.ofFn (fun i => Signed.encode (a i)) ++
    List.ofFn (fun i => Signed.encode (b i))

/-- First free word after the original headers and two arrays. -/
@[expose, local wram_arith] def directoryBase (L : ℕ) : ℕ := 5 + 2 * 10 ^ L

/-- The compact three-word descriptors follow the computed shared directory. -/
@[expose] def recordBase (L m t : ℕ) : ℕ :=
  directoryBase L + (m - t + 1) * 10 ^ L

/-- The compact value table follows the actual number of emitted descriptors. -/
@[expose] def valueBase (L m t : ℕ) : ℕ := recordBase L m t + 3 * (boxes L m t).card

/-- The query stack starts after every retained compact value. -/
@[expose] def stackBase (L m t : ℕ) : ℕ := valueBase L m t + (boxes L m t).card

/-- One original-input address envelope covers setup and the complete native query stack. -/
@[expose, local wram_arith] def originalAddressBound (L m t : ℕ) : ℕ :=
  10000 * (L + m + t + (L + 1) * 10 ^ L + 64)

/-- Preparation includes actual original-header adaptation, shared geometry and retained values. -/
@[expose] def preparationTime (L m t : ℕ) : ℕ :=
  4 * L + 21 + BoxTable.geometryTime L m t + 328 * (boxes L m t).card + 8

@[simp] theorem length_input (L m t : ℕ) (q : Fin (10 ^ L))
    (a b : Fin (10 ^ L) → ℤ) : (input L m t q a b).length = 4 + 2 * 10 ^ L := by
  simp only [input, List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  omega

/-- Actual initialized headers and array words have their original contents. -/
theorem input_readback (L m t : ℕ) (q : Fin (10 ^ L)) (a b : Fin (10 ^ L) → ℤ) :
    let x : Data registers := (State.init (input L m t q a b)).data
    x.mem 1 = L ∧ x.mem 2 = m ∧ x.mem 3 = t ∧ x.mem 4 = q.val ∧
      (∀ i : Fin (10 ^ L), x.mem (5 + i.val) = Signed.encode (a i)) ∧
      (∀ i : Fin (10 ^ L), x.mem (5 + 10 ^ L + i.val) = Signed.encode (b i)) := by
  dsimp only
  refine ⟨by simp [State.init, Data.init, input], by simp [State.init, Data.init, input],
    by simp [State.init, Data.init, input], by simp [State.init, Data.init, input], ?_, ?_⟩
  · intro i
    have h := Data.init_realizes_append (r := registers) [L, m, t, q.val]
      (List.ofFn (fun j => Signed.encode (a j))) (List.ofFn (fun j => Signed.encode (b j)))
    have hr := h ⟨i.val, by simp⟩
    simpa [State.init, input, Block.read, List.append_assoc] using hr
  · intro i
    have hfive (n : ℕ) : 1 + (1 + (1 + (1 + (1 + n)))) = 5 + n := by omega
    have h := Data.init_realizes_append (r := registers)
      ([L, m, t, q.val] ++ List.ofFn (fun j => Signed.encode (a j)))
      (List.ofFn (fun j => Signed.encode (b j))) []
    have hr := h ⟨i.val, by simp⟩
    simpa [State.init, input, Block.read, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm, hfive] using hr

/-- Original source and scalar envelopes derive the machine input-fit predicate. -/
theorem input_fits {w L m t A B : ℕ} (q : Fin (10 ^ L)) (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (haddr : Fits (w + 2) (originalAddressBound L m t))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    InputFits (w + 2) (input L m t q a b) := by
  have hT : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · rw [length_input]
    exact haddr.of_le (by wram_omega)
  · intro v hv
    simp only [input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (hv | hv) | hv
    · rcases hv with rfl | rfl | rfl | rfl <;> exact haddr.of_le (by wram_omega [q.isLt])
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact (Signed.encode_fits (hmag.of_natAbs_le ((ha i).trans (by wram_omega)))).mono (by omega)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact (Signed.encode_fits (hmag.of_natAbs_le ((hb i).trans (by wram_omega)))).mono (by omega)

/-- The larger query envelope also covers every unchanged box-table signed operation. -/
theorem table_magnitudeBound_le (L A B : ℕ) :
    A + B + 10 ^ L * (A * B) ≤ magnitudeBound L A B := by
  have hp : 10 ^ L ≤ 10 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _

/-- The computed compact box count and original geometry fit the complete query envelope. -/
theorem constructor_address_le (L m t : ℕ) (hm : m ≤ L) :
    100 * (directoryBase L + 5 + (5 + 10 ^ L) + L + m + t +
      (m - t + 1) * 10 ^ L + 10) ≤ originalAddressBound L m t := by
  have hS : (m - t + 1) * 10 ^ L ≤ (L + 1) * 10 ^ L :=
    Nat.mul_le_mul_right _ (by omega)
  have hT : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  wram_omega

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

attribute [local wram_arith] directoryBase recordBase valueBase stackBase
  originalAddressBound preparationTime

/-- Read the four actual scalar input words, leaving memory unchanged. -/
theorem exec_inputHeaders {w L m t Q : ℕ} (x : Data registers)
    (hL : x.mem 1 = L) (hm : x.mem 2 = m) (ht : x.mem 3 = t) (hQ : x.mem 4 = Q)
    (hfit : Fits w 4) :
    ∃ y, ExecWithin w inputHeaders x y 8 ∧ y.regs BoxTable.Reg.levels = L ∧
      y.regs BoxTable.Reg.inner = m ∧ y.regs BoxTable.Reg.threshold = t ∧
      y.regs Reg.query = Q ∧ y.mem = x.mem := by
  wram_exec * [inputHeaders, hL, hm, ht, hQ]
  wram_simp

/-- Complete original-input adaptation computes the actual span and array/directory pointers. -/
theorem exec_loadInput {w L m t Q : ℕ} (x : Data registers)
    (hL : x.mem 1 = L) (hm : x.mem 2 = m) (ht : x.mem 3 = t) (hQ : x.mem 4 = Q)
    (hfit : Fits w (2 * 10 ^ L + L + 16)) :
    ∃ y, ExecWithin w loadInput x y (4 * L + 21) ∧
      y.regs BoxTable.Reg.levels = L ∧ y.regs BoxTable.Reg.inner = m ∧
      y.regs BoxTable.Reg.threshold = t ∧ y.regs Reg.query = Q ∧
      y.regs BoxTable.Reg.arrayA = 5 ∧ y.regs BoxTable.Reg.arrayB = 5 + 10 ^ L ∧
      y.regs BoxTable.Reg.directory = directoryBase L ∧ y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold loadInput inputPointers
  wram_call (exec_inputHeaders x hL hm ht hQ (by fits))
    with a ⟨aL, am, ath, aQ, haμ⟩
  wram_call (BoxTable.exec_constants a (by fits))
    with b ⟨_, _, b10, _, _, hbμ, bf⟩
  wram_call (BoxTable.exec_span b (by regs_frame) b10 (by fits))
    with c ⟨cT, _, hcμ, cf⟩
  wram_exec *
  refine ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by wram_simp, by wram_simp, by wram_simp; wram_omega,
    by wram_simp; exact hcμ.trans (hbμ.trans haμ)⟩

/-- Prepare the real query table from original caller words and canonical signed leaf arrays. -/
theorem exec_prepare {w L m t A B : ℕ} (hmL : m ≤ L) (x : Data registers)
    (q : Fin (10 ^ L)) (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (hL : x.mem 1 = L) (hm : x.mem 2 = m) (ht : x.mem 3 = t) (hQ : x.mem 4 = q.val)
    (hleft : ∀ i : Fin (10 ^ L), x.mem (5 + i.val) = Signed.encode (a i))
    (hright : ∀ i : Fin (10 ^ L), x.mem (5 + 10 ^ L + i.val) = Signed.encode (b i))
    (haddr : Fits (w + 2) (originalAddressBound L m t))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    ∃ y, ExecWithin (w + 2) prepare x y (preparationTime L m t) ∧
      y.regs BoxTable.Reg.levels = L ∧ y.regs BoxTable.Reg.inner = m ∧
      y.regs BoxTable.Reg.threshold = t ∧ y.regs Reg.query = q.val ∧
      y.regs BoxTable.Reg.height = m - t ∧ y.regs BoxTable.Reg.span = 10 ^ L ∧
      y.regs BoxTable.Reg.directory = directoryBase L ∧
      y.regs BoxTable.Reg.records = recordBase L m t ∧
      y.regs BoxTable.Reg.values = valueBase L m t ∧
      y.regs BoxTable.Reg.count = (boxes L m t).card ∧
      y.regs BoxTable.Reg.arrayA = 5 ∧ y.regs BoxTable.Reg.arrayB = 5 + 10 ^ L ∧
      Readback m t (directoryBase L) (valueBase L m t) 5 (5 + 10 ^ L)
        (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ)) y.mem ∧
      (∀ p, ¬(directoryBase L ≤ p ∧ p < stackBase L m t) → y.mem p = x.mem p) := by
  have hT : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨u, hu, uL, um, ut, uQ, uA, uB, uD, uμ⟩ :=
    exec_loadInput (w := w + 2) (L := L) (m := m) (t := t) (Q := q.val) x hL hm ht hQ
      (by wram_omega)
  have htable : GenericRAM.Signed.Fits w (A + B + 10 ^ L * (A * B) : ℕ) :=
    hmag.of_natAbs_le (by
      simpa only [← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_pow,
        Int.natAbs_natCast] using table_magnitudeBound_le L A B)
  obtain ⟨y, hy, yL, ym, yt, yH, yT, yD, yR, yV, yK, yA, yB, ydir, yvalues, yframe⟩ :=
    BoxTable.exec_constructor (L := L) (m := m) (t := t) (D := directoryBase L)
      (AA := 5) (BB := 5 + 10 ^ L) u
      (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ))
      (fun τ => ha _) (fun τ => hb _) uL um ut uD uA uB
      (by wram_omega) (by wram_omega)
      (fun i => by simpa only [uμ, BoxTable.leafIndex_leafAt] using hleft i)
      (fun i => by simpa only [uμ, BoxTable.leafIndex_leafAt] using hright i)
      (haddr.of_le (constructor_address_le L m t hmL)) htable
  have yQ : y.regs Reg.query = q.val := by regs_frame
  refine ⟨y, (hu.seq hy).mono (by wram_omega),
    yL, ym, yt, yQ, yH, yT, yD, yR, yV, yK, yA, yB, ?_, fun p hp => ?_⟩
  · refine ⟨fun i => ?_, fun i => ?_, ydir, yvalues⟩
    · rw [yframe _ (by have := i.isLt; wram_omega), uμ]
      simpa only [BoxTable.leafIndex_leafAt] using hleft i
    · rw [yframe _ (by have := i.isLt; wram_omega), uμ]
      simpa only [BoxTable.leafIndex_leafAt] using hright i
  · rw [yframe p (by wram_omega), uμ]

/-- Actual initialized preparation derives input fit and bounded final data while exposing
the same native table witness consumed by the subsequent query. -/
theorem exec_prepare_input {w L m t A B : ℕ} (hmL : m ≤ L)
    (q : Fin (10 ^ L)) (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (haddr : Fits (w + 2) (originalAddressBound L m t))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    InputFits (w + 2) (input L m t q a b) ∧
    ∃ y, ExecWithin (w + 2) prepare (State.init (input L m t q a b)).data y
        (preparationTime L m t) ∧ y.Bounded (w + 2) ∧
      y.regs BoxTable.Reg.levels = L ∧ y.regs BoxTable.Reg.inner = m ∧
      y.regs BoxTable.Reg.threshold = t ∧ y.regs Reg.query = q.val ∧
      y.regs BoxTable.Reg.height = m - t ∧ y.regs BoxTable.Reg.span = 10 ^ L ∧
      y.regs BoxTable.Reg.directory = directoryBase L ∧
      y.regs BoxTable.Reg.records = recordBase L m t ∧
      y.regs BoxTable.Reg.values = valueBase L m t ∧
      y.regs BoxTable.Reg.count = (boxes L m t).card ∧
      y.regs BoxTable.Reg.arrayA = 5 ∧ y.regs BoxTable.Reg.arrayB = 5 + 10 ^ L ∧
      Readback m t (directoryBase L) (valueBase L m t) 5 (5 + 10 ^ L)
        (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ)) y.mem ∧
      (∀ p, ¬(directoryBase L ≤ p ∧ p < stackBase L m t) →
        y.mem p = (State.init (input L m t q a b) : State registers).data.mem p) := by
  have hi := input_fits q a b ha hb haddr hmag
  obtain ⟨hL, hm, ht, hQ, hleft, hright⟩ := input_readback L m t q a b
  obtain ⟨y, he, hrest⟩ := exec_prepare hmL (State.init (input L m t q a b)).data
    q a b ha hb hL hm ht hQ hleft hright haddr hmag
  exact ⟨hi, y, he, he.bounded (Data.Bounded.init hi), hrest⟩

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery
