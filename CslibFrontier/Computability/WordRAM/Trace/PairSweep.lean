/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# A fixed native sweep writes the circuit graph's feed and deliver pairs

Each ordered gate argument or designated output gives one consumer record. The sweep
remembers the latest free incidence of each source wire in an indexed table. A record
creates one trivalent junction, emits its two pairs, and saves the junction's onward
incidence as the upstream slot for the next use of the wire.

* `code_exec`: the complete native scan takes exactly 21 ticks per consumer and two to stop.
* `prefix_upstream`: the scratch table implements the ordered fan-out chains.
* `final_pairs`: every final raw pair has the correct graph endpoint indices.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace PairReg

/-- Address of the next ordered two-word consumer record. -/
abbrev uses : Fin 10 := 0
/-- Address of the next four-word pair record. -/
abbrev pairs : Fin 10 := 1
/-- Base of the table indexed by the consumed wire. -/
abbrev table : Fin 10 := 2
/-- First raw incidence slot of the next junction. -/
abbrev junction : Fin 10 := 3
/-- Number of consumer records left. -/
abbrev remaining : Fin 10 := 4
/-- Literal one. -/
abbrev one : Fin 10 := 5
/-- Literal zero. -/
abbrev zero : Fin 10 := 6
/-- Address of the consumed wire's upstream slot in the table. -/
abbrev cell : Fin 10 := 7
/-- The consumed wire index followed by its earlier endpoint. -/
abbrev prev : Fin 10 := 8
/-- Incidence slot of the consuming gate or output. -/
abbrev owner : Fin 10 := 9

end PairReg

open PairReg

private def bump (d : Fin 10) : Code .exact 10 := .op (.exactBin .add d d one)

private def readUse : Code .exact 10 :=
  .seq (.op (.load prev uses)) <|
    .seq (bump uses) <|
      .seq (.op (.load owner uses)) <|
        .seq (bump uses) <|
          .seq (.op (.exactBin .add cell table prev)) (.op (.load prev cell))

private def putEndpoint (r : Fin 10) : Code .exact 10 :=
  .seq (.op (.store pairs r)) (bump pairs)

private def emitPairs : Code .exact 10 :=
  .seq (putEndpoint prev) <|
    .seq (putEndpoint junction) <|
      .seq (bump junction) <|
        .seq (putEndpoint junction) <|
          .seq (putEndpoint owner) <|
            .seq (bump junction) <|
              .seq (.op (.store cell junction)) <|
                .seq (bump junction) (.op (.exactBin .sub remaining remaining one))

/-- One ordered consumer creates a new three-port junction. The new pairs join the previous
source to the junction and the junction to the consumer. The table saves the onward port. -/
def body : Code .exact 10 := .seq readUse emitPairs

/-- Process ordered consumer records without scanning any existing wire or pair. -/
def code : Code .exact 10 := .loop (.lt zero remaining) body

/-- The physical state after emitting the feed and deliver pairs of one consumer. -/
def stepData (x : Data 10) : Data 10 :=
  let u := x.regs uses
  let d := x.regs pairs
  let j := x.regs junction
  let a := x.regs table + x.mem u
  let p := x.mem a
  let q := x.mem (u + 1)
  let y := ((((x.set uses (u + 2)).set owner q).set cell a).set prev p)
  let z := ((((y.write d p).write (d + 1) j).write (d + 2) (j + 1)).write (d + 3) q).write
    a (j + 2)
  ((z.set pairs (d + 4)).set junction (j + 3)).set remaining (x.regs remaining - 1)

/-- The arithmetic and address bounds for one active consumer iteration. -/
structure StepFits (w : ℕ) (x : Data 10) : Prop where
  /-- Two source words and the new source cursor fit. -/
  uses : Fits w (x.regs PairReg.uses + 2)
  /-- Four output words and the new output cursor fit. -/
  pairs : Fits w (x.regs PairReg.pairs + 4)
  /-- All three junction incidence indices and the next base fit. -/
  junction : Fits w (x.regs PairReg.junction + 3)
  /-- The updated upstream slot's table address fits. -/
  table : Fits w (x.regs PairReg.table + x.mem (x.regs PairReg.uses))
  /-- The current count fits a word. -/
  count : Fits w (x.regs PairReg.remaining)
  /-- An actual consumer remains. -/
  nonempty : 0 < x.regs PairReg.remaining

/-- Processing a consumer, emitting both pairs and publishing its onward slot costs nineteen
native arithmetic, load and store instructions. -/
theorem body_exec (w : ℕ) (x : Data 10) (hone : x.regs one = 1) (h : StepFits w x) :
    Exec w body x (stepData x) 19 := by
  have hu := h.uses
  have hp := h.pairs
  have hj := h.junction
  have ht := h.table
  have hc := h.count.of_le (Nat.sub_le (x.regs remaining) 1)
  have hd := h.nonempty
  have hu₁ := hu.of_le (show x.regs uses + 1 ≤ x.regs uses + 2 by omega)
  have hp₁ := hp.of_le (show x.regs pairs + 1 ≤ x.regs pairs + 4 by omega)
  have hp₂ := hp.of_le (show x.regs pairs + 2 ≤ x.regs pairs + 4 by omega)
  have hp₃ := hp.of_le (show x.regs pairs + 3 ≤ x.regs pairs + 4 by omega)
  have hj₁ := hj.of_le (show x.regs junction + 1 ≤ x.regs junction + 3 by omega)
  have hj₂ := hj.of_le (show x.regs junction + 2 ≤ x.regs junction + 3 by omega)
  have next (a k : ℕ) : a + k + 1 = a + (k + 1) := by omega
  refine WP.Exact.exec ?_
  wram_exec [body, readUse, emitPairs, bump, putEndpoint, hone, hu, hu₁, hp, hp₁, hp₂, hp₃,
    hj, hj₁, hj₂, ht, hc, hd, next]
  ext i : 2
  · fin_cases i <;> wram_simp [stepData]
  · rfl

/-- The cursor and count updates of a pair emission are independent of the wire read. -/
theorem step_regs (x : Data 10) :
    (stepData x).regs uses = x.regs uses + 2 ∧
    (stepData x).regs pairs = x.regs pairs + 4 ∧
    (stepData x).regs junction = x.regs junction + 3 ∧
    (stepData x).regs table = x.regs table ∧
    (stepData x).regs remaining = x.regs remaining - 1 ∧
    (stepData x).regs one = x.regs one ∧
    (stepData x).regs zero = x.regs zero := by
  wram_simp [stepData]

/-- A native emission writes exactly the two ordered links and updates the indexed scratch
entry for the consumed wire. No other memory cell changes. -/
theorem step_mem (x : Data 10) :
    let u := x.regs uses
    let d := x.regs pairs
    let j := x.regs junction
    let a := x.regs table + x.mem u
    let next := Function.update (Function.update (Function.update (Function.update x.mem
      d (x.mem a)) (d + 1) j) (d + 2) (j + 1)) (d + 3) (x.mem (u + 1))
    (stepData x).mem = Function.update next a (j + 2) := by
  simp only [stepData, Data.set_mem, Data.write_mem]

/-- Disjoint consecutive source, per-wire scratch and pair-output regions. -/
structure Layout where
  /-- Base of the two-word source records. -/
  useBase : ℕ
  /-- Base of one scratch word per original wire. -/
  tableBase : ℕ
  /-- Base of the four-word pair records. -/
  pairBase : ℕ
  /-- Number of original signals, occupying the first raw vertex ordinals. -/
  wireCount : ℕ
  /-- Number of ordered circuit argument and output consumers. -/
  count : ℕ

/-- The three native regions occur in order without overlap. -/
@[expose] def Layout.Separated (L : Layout) : Prop :=
  L.useBase + 2 * L.count ≤ L.tableBase ∧ L.tableBase + L.wireCount ≤ L.pairBase

/-- Simultaneously bound the native addresses and all raw incidence slot indices. -/
@[expose] def Layout.endBound (L : Layout) : ℕ :=
  max (L.pairBase + 4 * L.count) (3 * (L.wireCount + L.count))

/-- Initial cursor values for the raw argument/output consumer sweep. -/
@[expose] def initial (L : Layout) (m : ℕ → ℕ) : Data 10 :=
  ⟨![L.useBase, L.pairBase, L.tableBase, 3 * L.wireCount, L.count, 1, 0, 0, 0, 0], m⟩

/-- Physical register and memory state after a prefix of the ordered consumers. -/
def afterUses : ℕ → Data 10 → Data 10
  | 0, x => x
  | k + 1, x => stepData (afterUses k x)

private theorem prefix_regs (k : ℕ) (x : Data 10) :
    (afterUses k x).regs uses = x.regs uses + 2 * k ∧
    (afterUses k x).regs pairs = x.regs pairs + 4 * k ∧
    (afterUses k x).regs junction = x.regs junction + 3 * k ∧
    (afterUses k x).regs table = x.regs table ∧
    (afterUses k x).regs remaining = x.regs remaining - k ∧
    (afterUses k x).regs one = x.regs one ∧
    (afterUses k x).regs zero = x.regs zero := by
  induction k with
  | zero => simp [afterUses]
  | succ k ih =>
    obtain ⟨hu, hp, hj, ht, hc, h₁, h₀⟩ := step_regs (afterUses k x)
    obtain ⟨hu', hp', hj', ht', hc', h₁', h₀'⟩ := ih
    simp only [afterUses, hu, hp, hj, ht, hc, h₁, h₀, hu', hp', hj', ht', hc', h₁', h₀']
    exact ⟨by omega, by omega, by omega, trivial, by omega, trivial, trivial⟩

/-- The sweep leaves the original circuit consumer records untouched at every prefix. -/
theorem prefix_source (L : Layout) (m : ℕ → ℕ) (hsep : L.Separated) (k a : ℕ)
    (ha : a < L.tableBase) : (afterUses k (initial L m)).mem a = m a := by
  have hr := hsep.2
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, hp, _, ht, _, _, _⟩ := prefix_regs k (initial L m)
    change (afterUses k (initial L m)).regs pairs = L.pairBase + 4 * k at hp
    change (afterUses k (initial L m)).regs table = L.tableBase at ht
    let x := afterUses k (initial L m)
    have hs : a ≠ L.tableBase + x.mem (x.regs uses) := by omega
    dsimp only [x] at hs
    simp only [afterUses, step_mem, hp, ht, Function.update_of_ne hs,
      Function.update_of_ne (show a ≠ L.pairBase + 4 * k + 3 by omega),
      Function.update_of_ne (show a ≠ L.pairBase + 4 * k + 2 by omega),
      Function.update_of_ne (show a ≠ L.pairBase + 4 * k + 1 by omega),
      Function.update_of_ne (show a ≠ L.pairBase + 4 * k by omega), ih]

/-- The single fixed sweep terminates in exactly 21 ticks per consumer and two ticks to stop.
The source pointer always reads the original record and the per-wire table index fits. -/
theorem code_exec (w : ℕ) (L : Layout) (m : ℕ → ℕ) (hsep : L.Separated)
    (hfit : Fits w L.endBound)
    (hwires : ∀ k < L.count, m (L.useBase + 2 * k) < L.wireCount) :
    Exec w code (initial L m) (afterUses L.count (initial L m)) (21 * L.count + 2) := by
  let x := initial L m
  have hp := hfit.of_le (le_max_left (L.pairBase + 4 * L.count) _)
  have hj := hfit.of_le (le_max_right _ (3 * (L.wireCount + L.count)))
  obtain ⟨huse, htable⟩ := hsep
  rw [Nat.mul_comm 21 L.count]
  refine Exec.loop (afterUses · x) L.count 19 ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, _, _, _, hc, _, hz⟩ := prefix_regs i x
    change _ = L.count - i at hc
    change _ = 0 at hz
    simp [Cond.Holds, hc, hz, hi]
  · obtain ⟨_, _, _, _, hc, _, hz⟩ := prefix_regs L.count x
    change _ = L.count - L.count at hc
    change _ = 0 at hz
    simp [Cond.Holds, hc, hz]
  · intro i hi
    obtain ⟨hu, hd, hj', ht, hc, h₁, _⟩ := prefix_regs i x
    change _ = L.useBase + 2 * i at hu
    change _ = L.pairBase + 4 * i at hd
    change _ = 3 * L.wireCount + 3 * i at hj'
    change _ = L.tableBase at ht
    change _ = L.count - i at hc
    have he := prefix_source L m ⟨huse, htable⟩ i (L.useBase + 2 * i) (by omega)
    have hwire := hwires i hi
    apply body_exec w (afterUses i x) (h₁.trans rfl)
    constructor
    · exact hp.of_le (by rw [hu]; omega)
    · exact hp.of_le (by rw [hd]; omega)
    · exact hj.of_le (by rw [hj']; omega)
    · exact hp.of_le (by rw [ht, hu, he]; omega)
    · exact hp.of_le (by rw [hc]; omega)
    · rwa [hc, Nat.sub_pos_iff_lt]

/-- In the ordered consumer graph, this is the raw output incidence of the wire or its
most recent junction strictly before the given consumer index. -/
@[expose] def upstream (L : Layout) (m : ℕ → ℕ) (wire : ℕ) : ℕ → ℕ
  | 0 => 3 * wire + 2
  | k + 1 =>
    if m (L.useBase + 2 * k) = wire then 3 * (L.wireCount + k) + 2 else upstream L m wire k

private theorem prefix_fields (L : Layout) (m : ℕ → ℕ) (k : ℕ) :
    (afterUses k (initial L m)).regs uses = L.useBase + 2 * k ∧
    (afterUses k (initial L m)).regs pairs = L.pairBase + 4 * k ∧
    (afterUses k (initial L m)).regs junction = 3 * (L.wireCount + k) ∧
    (afterUses k (initial L m)).regs table = L.tableBase := by
  obtain ⟨hu, hp, hj, ht, _, _, _⟩ := prefix_regs k (initial L m)
  exact ⟨hu, hp, by rw [Nat.mul_add]; exact hj, ht⟩

/-- At each prefix the upstream table follows the graph's ordered fan-out chains. -/
theorem prefix_upstream (L : Layout) (m : ℕ → ℕ) (hsep : L.Separated)
    (hinit : ∀ wire < L.wireCount, m (L.tableBase + wire) = 3 * wire + 2)
    (wire : ℕ) (hw : wire < L.wireCount) (k : ℕ) (hk : k ≤ L.count) :
    (afterUses k (initial L m)).mem (L.tableBase + wire) = upstream L m wire k := by
  have ht := hsep.2
  have huse := hsep.1
  induction k with
  | zero => exact hinit wire hw
  | succ k ih =>
    obtain ⟨hu, hp, hj, hz⟩ := prefix_fields L m k
    have he := prefix_source L m hsep k (L.useBase + 2 * k) (by omega)
    simp only [afterUses, step_mem, hu, hp, hj, hz, he, upstream]
    split
    · rename_i h
      rw [h, Function.update_self]
    · rename_i h
      have he' : L.tableBase + wire ≠ L.tableBase + m (L.useBase + 2 * k) := by omega
      rw [Function.update_of_ne he',
        Function.update_of_ne (show L.tableBase + wire ≠ L.pairBase + 4 * k + 3 by omega),
        Function.update_of_ne (show L.tableBase + wire ≠ L.pairBase + 4 * k + 2 by omega),
        Function.update_of_ne (show L.tableBase + wire ≠ L.pairBase + 4 * k + 1 by omega),
        Function.update_of_ne (show L.tableBase + wire ≠ L.pairBase + 4 * k by omega)]
      exact ih (by omega)

/-- The two pairs of the new junction, serialized in feed-then-deliver order. -/
@[expose] def pairWords (L : Layout) (m : ℕ → ℕ) (k : ℕ) : Fin 4 → ℕ :=
  let vertex := L.wireCount + k
  ![upstream L m (m (L.useBase + 2 * k)) k, 3 * vertex, 3 * vertex + 1,
    m (L.useBase + 2 * k + 1)]

private theorem emits_at (L : Layout) (m : ℕ → ℕ) (hsep : L.Separated)
    (hwires : ∀ k < L.count, m (L.useBase + 2 * k) < L.wireCount)
    (hinit : ∀ wire < L.wireCount, m (L.tableBase + wire) = 3 * wire + 2)
    (k : ℕ) (hk : k < L.count) (j : Fin 4) :
    (afterUses (k + 1) (initial L m)).mem (L.pairBase + 4 * k + j.val) = pairWords L m k j := by
  have huse := hsep.1
  have ht := hsep.2
  have hw := hwires k hk
  have hj' := j.isLt
  obtain ⟨hu, hp, hj, hz⟩ := prefix_fields L m k
  have hsource := prefix_source L m hsep k (L.useBase + 2 * k) (by omega)
  have howner := prefix_source L m hsep k (L.useBase + 2 * k + 1) (by omega)
  have hprev := prefix_upstream L m hsep hinit _ hw k (by omega)
  simp only [afterUses, step_mem, hu, hp, hj, hz, hsource, howner, hprev]
  rw [Function.update_of_ne (show
    L.pairBase + 4 * k + j.val ≠ L.tableBase + m (L.useBase + 2 * k) by omega)]
  fin_cases j <;> simp only [pairWords, Nat.add_zero, Function.update_self,
    Function.update_of_ne (by omega : L.pairBase + 4 * k + 2 ≠ L.pairBase + 4 * k + 3),
    Function.update_of_ne (by omega : L.pairBase + 4 * k + 1 ≠ L.pairBase + 4 * k + 3),
    Function.update_of_ne (by omega : L.pairBase + 4 * k + 1 ≠ L.pairBase + 4 * k + 2),
    Function.update_of_ne (by omega : L.pairBase + 4 * k ≠ L.pairBase + 4 * k + 3),
    Function.update_of_ne (by omega : L.pairBase + 4 * k ≠ L.pairBase + 4 * k + 2),
    Function.update_of_ne (by omega : L.pairBase + 4 * k ≠ L.pairBase + 4 * k + 1)] <;> rfl

private theorem earlier_output (L : Layout) (m : ℕ → ℕ) (hsep : L.Separated)
    (hwires : ∀ k < L.count, m (L.useBase + 2 * k) < L.wireCount)
    (k : ℕ) (hk : k < L.count) (a : ℕ) (ha : L.pairBase ≤ a)
    (ha' : a < L.pairBase + 4 * k) :
    (afterUses (k + 1) (initial L m)).mem a = (afterUses k (initial L m)).mem a := by
  have huse := hsep.1
  have ht := hsep.2
  have hw := hwires k hk
  obtain ⟨hu, hp, _, hz⟩ := prefix_fields L m k
  have hsource := prefix_source L m hsep k (L.useBase + 2 * k) (by omega)
  simp only [afterUses, step_mem, hu, hp, hz, hsource,
    Function.update_of_ne (show a ≠ L.tableBase + m (L.useBase + 2 * k) by omega),
    Function.update_of_ne (show a ≠ L.pairBase + 4 * k + 3 by omega),
    Function.update_of_ne (show a ≠ L.pairBase + 4 * k + 2 by omega),
    Function.update_of_ne (show a ≠ L.pairBase + 4 * k + 1 by omega),
    Function.update_of_ne (show a ≠ L.pairBase + 4 * k by omega)]

/-- Every original consumer emits exactly its graph's feed and deliver pairs into the final
contiguous output, even when several consumers read the same original wire. -/
theorem final_pairs (L : Layout) (m : ℕ → ℕ) (hsep : L.Separated)
    (hwires : ∀ k < L.count, m (L.useBase + 2 * k) < L.wireCount)
    (hinit : ∀ wire < L.wireCount, m (L.tableBase + wire) = 3 * wire + 2)
    (i : Fin L.count) (j : Fin 4) :
    (afterUses L.count (initial L m)).mem (L.pairBase + 4 * i.val + j.val) =
      pairWords L m i.val j := by
  have h (k : ℕ) (hi : i.val < k) (hk : k ≤ L.count) :
      (afterUses k (initial L m)).mem (L.pairBase + 4 * i.val + j.val) =
        pairWords L m i.val j := by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain he | he := Nat.lt_or_eq_of_le (show i.val ≤ k by omega)
      · rw [earlier_output L m hsep hwires k (by omega) _ (by omega) (by omega)]
        exact ih he (by omega)
      · rw [← he]
        exact emits_at L m hsep hwires hinit _ i.isLt j
  exact h L.count i.isLt le_rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
