/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Solver
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Foundations.Data.List.Filter
import Mathlib.Tactic.Ring

/-!
# Candidate buffers for matroid-intersection independence tests

The exchange-graph builder `Cslib.Algorithms.Lean.Matroid.exchTablesM` passes an insertion
or an exchange to each independence test. On indexed candidates, a block stores one membership
word per element. `withCandidate` installs the query in that block, runs a supplied Word-RAM
program on the candidate, and restores the original set. The program may use registers and
memory outside the calling convention. `withCandidate_exec` adds four host instructions to
the callee's exact instruction count for an insertion, or eight for an exchange. The choice
between these two call sites is made when assembling the source/sink and arc filters.

On `n` distinct vertices with a current set of size `k`, `exchTables_candidateInstructions`
sums the argument writes over the four filters to give `8 * (n - k) * (1 + 2 * k)`.
Enumeration, initialization, graph storage and graph search are separate parts of the solver.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM
open Cslib.Algorithms.Lean.Matroid (exchangeCandidate exchPairs length_exchPairs)

variable {r w : ℕ}

/-- Register convention for a call. Positions in the injective register map are 0 for the
buffer base, 1 for an optional erased index, 2 for the inserted index, 3 and 4 for the constant
words zero and one, and 5 for address scratch. -/
structure Positioned (g : Fin 6 ↪ Fin r) (b : Block) (x : Option (Fin b.length))
    (y : Fin b.length) (d : Data r) : Prop where
  /-- The base register points at the candidate buffer. -/
  base : d.regs (g 0) = b.base
  /-- The erased index is needed only for an exchange. -/
  removed : ∀ i ∈ x, d.regs (g 1) = i.val
  /-- The new index is used at both call sites. -/
  added : d.regs (g 2) = y.val
  /-- The zero-word register. -/
  zero : d.regs (g 3) = 0
  /-- The one-word register. -/
  one : d.regs (g 4) = 1

private theorem Positioned.of_frame {g : Fin 6 ↪ Fin r} {b x y} {d e : Data r}
    (p : Positioned g b x y d) (hf : ∀ k ≠ g 5, e.regs k = d.regs k) : Positioned g b x y e :=
  ⟨(hf _ (g.injective.ne (by decide))).trans p.base,
    fun i hi => (hf _ (g.injective.ne (by decide))).trans (p.removed i hi),
    (hf _ (g.injective.ne (by decide))).trans p.added,
    (hf _ (g.injective.ne (by decide))).trans p.zero,
    (hf _ (g.injective.ne (by decide))).trans p.one⟩

/-- Install a candidate query or restore the original set with two indexed writes per
exchange and one per insertion. -/
@[expose] def candidateEdits (g : Fin 6 ↪ Fin r) (exchange restore : Bool) : Code .standard r :=
  let writeY := writeAt (g 5) (g 0) (g 2) (if restore then g 3 else g 4)
  if exchange then
    .seq (writeAt (g 5) (g 0) (g 1) (if restore then g 4 else g 3)) writeY
  else writeY

/-- Run a supplied independence program between installing and restoring its candidate set.
Set `exchange` to false for source/sink tests and true for arc tests. -/
@[expose] def withCandidate (g : Fin 6 ↪ Fin r) (exchange : Bool) (ask : Code .standard r) :
    Code .standard r :=
  .seq (candidateEdits g exchange false) (.seq ask (candidateEdits g exchange true))

/-- Combined length of the straight-line code installing and restoring a query. -/
@[expose] def candidateInstructions (g : Fin 6 ↪ Fin r) (exchange : Bool) : ℕ :=
  (candidateEdits g exchange false).size + (candidateEdits g exchange true).size

/-- The two indexed writes at an insertion take four instructions. An exchange needs four writes. -/
theorem candidateInstructions_eq (g : Fin 6 ↪ Fin r) (exchange : Bool) :
    candidateInstructions g exchange = if exchange then 8 else 4 := by
  cases exchange <;> rfl

private def edited {n : ℕ} (f : Fin n → ℕ) (x : Option (Fin n)) (y : Fin n)
    (old new : ℕ) : Fin n → ℕ :=
  Function.update (x.elim f fun i => Function.update f i old) y new

private theorem write_exec {g : Fin 6 ↪ Fin r} {b : Block} {i : Fin b.length} {d : Data r}
    {idx src : Fin 6} {v : ℕ} {f : Fin b.length → ℕ}
    (hs : src ≠ 5) (hp : d.regs (g 0) = b.base) (hi : d.regs (g idx) = i.val)
    (hv : d.regs (g src) = v) (hw : Fits w (b.base + i.val)) (hm : b.Realizes d.mem f) :
    ∃ e, Exec w (writeAt (g 5) (g 0) (g idx) (g src)) d e 2 ∧
      b.Realizes e.mem (Function.update f i v) ∧
      (∀ k ≠ g 5, e.regs k = d.regs k) ∧ (∀ a, ¬b.Owns a → e.mem a = d.mem a) := by
  have h := writeAt_exec (tmp := g 5) (idx := g idx) (src := g src) (ptr := g 0) (x := d)
    (g.injective.ne hs) (by simpa only [hp, hi] using hw)
  rw [hp, hi, hv] at h
  refine ⟨_, h, hm.update i v, ?_, ?_⟩
  · intro k hk
    simp [Function.update_of_ne hk]
  · intro a ha
    have hne : a ≠ b.base + i.val := by
      rintro rfl
      exact ha ⟨by omega, Nat.add_lt_add_left i.isLt _⟩
    simp [Function.update_of_ne hne]

private theorem edits_exec {g : Fin 6 ↪ Fin r} {b : Block} {x : Option (Fin b.length)}
    {y : Fin b.length} {d : Data r} {f : Fin b.length → ℕ} (restore : Bool)
    (p : Positioned g b x y d) (hw : ∀ i : Fin b.length, Fits w (b.base + i.val))
    (hm : b.Realizes d.mem f) :
    ∃ e, Exec w (candidateEdits g x.isSome restore) d e (if x.isSome then 4 else 2) ∧
      b.Realizes e.mem (edited f x y restore.toNat (!restore).toNat) ∧
      (∀ k ≠ g 5, e.regs k = d.regs k) ∧ (∀ a, ¬b.Owns a → e.mem a = d.mem a) := by
  have add {d' : Data r} {f' : Fin b.length → ℕ} (h : Positioned g b x y d')
      (hf : b.Realizes d'.mem f') :=
    write_exec (idx := 2) (src := if restore then 3 else 4) (v := (!restore).toNat)
      (by cases restore <;> decide) h.base h.added
      (by cases restore <;> first | exact h.zero | exact h.one) (hw y) hf
  cases x with
  | none =>
    simpa [candidateEdits, edited, apply_ite g] using add p hm
  | some i =>
    obtain ⟨e, he, hbits, hregs, hmem⟩ :=
      write_exec (idx := 1) (src := if restore then 4 else 3) (v := restore.toNat)
        (by cases restore <;> decide) p.base (p.removed i (by simp))
        (by cases restore <;> first | exact p.zero | exact p.one) (hw i) hm
    obtain ⟨z, hz, hzbits, hzregs, hzmem⟩ := add (p.of_frame hregs) hbits
    refine ⟨z, ?_, hzbits, fun k hk => (hzregs k hk).trans (hregs k hk),
      fun a ha => (hzmem a ha).trans (hmem a ha)⟩
    simpa [candidateEdits, apply_ite g] using he.seq hz

/-- One word per ground element, equal to one precisely on the represented set. -/
@[expose] def membership {n : ℕ} (I : Finset (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ I then 1 else 0

private theorem edit_prepare {n : ℕ} (I : Finset (Fin n)) (x : Option (Fin n)) (y : Fin n) :
    edited (membership I) x y 0 1 = membership (exchangeCandidate I y x) := by
  funext k
  cases x with
  | none => by_cases h : k = y <;> simp [edited, membership, exchangeCandidate,
      Function.update_apply, h]
  | some i => by_cases h : k = y <;> by_cases h' : k = i <;>
      simp [edited, membership, exchangeCandidate, Function.update_apply, h, h']

private theorem edit_restore {n : ℕ} (I : Finset (Fin n)) (x : Option (Fin n)) (y : Fin n)
    (hx : ∀ i ∈ x, i ∈ I) (hy : y ∉ I) :
    edited (membership (exchangeCandidate I y x)) x y 1 0 = membership I := by
  funext k
  cases x with
  | none => by_cases h : k = y <;> simp [edited, membership, exchangeCandidate,
      Function.update_apply, h, hy]
  | some i =>
    have hi := hx i (by simp)
    by_cases h : k = y <;> by_cases h' : k = i <;>
      simp_all [edited, membership, exchangeCandidate, Function.update_apply]

/-- At the call boundary the bitmap encodes precisely the solver's independence query.
For every actual run of the supplied program preserving that buffer and its register arguments,
its answer registers and private memory survive restoration. The two indexed writes around
an insertion cost four instructions in total, and the four around an exchange cost eight.
The caller's boundedness is also available to the supplied program on the prepared state. -/
theorem withCandidate_exec {g : Fin 6 ↪ Fin r} {b : Block} {x : Option (Fin b.length)}
    {y : Fin b.length} {d : Data r} (ask : Code .standard r) (I : Finset (Fin b.length))
    (p : Positioned g b x y d) (hw : ∀ i : Fin b.length, Fits w (b.base + i.val))
    (hm : b.Realizes d.mem fun i => if i ∈ I then 1 else 0)
    (hx : ∀ i ∈ x, i ∈ I) (hy : y ∉ I) :
    ∃ a, (d.Bounded w → a.Bounded w) ∧ Positioned g b x y a ∧
      b.Realizes a.mem (fun i => if i ∈ exchangeCandidate I y x then 1 else 0) ∧
      (∀ k ≠ g 5, a.regs k = d.regs k) ∧ (∀ k, ¬b.Owns k → a.mem k = d.mem k) ∧
      ∀ z t, Exec w ask a z t → Positioned g b x y z →
        b.Realizes z.mem (fun i => if i ∈ exchangeCandidate I y x then 1 else 0) →
        ∃ z', Exec w (withCandidate g x.isSome ask) d z' (t + candidateInstructions g x.isSome) ∧
          b.Realizes z'.mem (fun i => if i ∈ I then 1 else 0) ∧
          (∀ k ≠ g 5, z'.regs k = z.regs k) ∧ (∀ k, ¬b.Owns k → z'.mem k = z.mem k) := by
  obtain ⟨a, ha, habits, haregs, hamem⟩ := edits_exec false p hw (f := membership I) hm
  rw [show Bool.false.toNat = 0 from rfl, show (!false).toNat = 1 from rfl,
    edit_prepare] at habits
  refine ⟨a, ha.bounded, p.of_frame haregs, habits, haregs, hamem, ?_⟩
  intro z t hrun pz hz
  obtain ⟨z', hz', hzbits, hzregs, hzmem⟩ :=
    edits_exec true pz hw (f := membership (exchangeCandidate I y x)) hz
  rw [show Bool.true.toNat = 1 from rfl, show (!true).toNat = 0 from rfl,
    edit_restore I x y hx hy] at hzbits
  refine ⟨z', ?_, hzbits, hzregs, hzmem⟩
  have h := ha.seq (hrun.seq hz')
  simpa only [withCandidate, candidateInstructions_eq,
    show (if x.isSome then 4 else 2) + (t + if x.isSome then 4 else 2) =
    t + if x.isSome then 8 else 4 by split <;> omega] using h

/-- Total instructions spent installing and restoring the arguments of both independent-set
oracles in one `exchTablesM` phase. The source and sink filters each use one insertion per
outside vertex, and the arc filters each use one exchange per pair. -/
theorem exchTables_candidateInstructions {α : Type*} [DecidableEq α] (g : Fin 6 ↪ Fin r)
    {V : List α} {I : Finset α} (hV : V.Nodup) (hI : I ⊆ V.toFinset) :
    2 * ((V.filter (· ∉ I)).length * candidateInstructions g false +
      (exchPairs V I).length * candidateInstructions g true) =
      8 * (V.length - I.card) * (1 + 2 * I.card) := by
  obtain ⟨hin, hout⟩ := hV.length_filter_mem_finset hI
  rw [length_exchPairs, hin, hout, candidateInstructions_eq, candidateInstructions_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

end Cslib.Algorithms.WordRAM.MatroidIntersection
