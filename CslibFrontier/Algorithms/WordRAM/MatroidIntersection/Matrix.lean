/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Search
public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Building a dense exchange graph from sparse exchange tables

The four input segments contain the source and target indices, then the pairs accepted by each
matroid in their original order. Each input index is one machine word. The second matroid's
pairs are reversed when writing the matrix.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatroidIntersection

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid

/-- The four solver tables have distinct word layouts and arc orientations. -/
inductive MatrixSegment where
  | source | target | first | second

namespace MatrixReg

/-- Base of the output matrix. -/
abbrev base : Fin 12 := 0

/-- Cursor into the sparse input. -/
abbrev cur : Fin 12 := 1

/-- Number of rows and columns. -/
abbrev pitch : Fin 12 := 6

/-- The constant one. -/
abbrev one : Fin 12 := 7

/-- The offset for original vertices. -/
abbrev two : Fin 12 := 8

/-- Row and address scratch. -/
abbrev row : Fin 12 := 9

/-- Column scratch. -/
abbrev col : Fin 12 := 10

/-- The constant zero. -/
abbrev zero : Fin 12 := 11

end MatrixReg

open MatrixReg

/-- Register holding the exclusive end of this segment. -/
@[expose] def MatrixSegment.endReg : MatrixSegment → Fin 12
  | .source => 2 | .target => 3 | .first => 4 | .second => 5

private def words {n : ℕ} : MatrixSegment → (Fin n × Fin n) → List ℕ
  | .source | .target => fun e => [e.1.val]
  | .first | .second => fun e => [e.1.val, e.2.val]

private def coords {n : ℕ} (k : MatrixSegment) (e : Fin n × Fin n) : Fin (2 + n) × Fin (2 + n) :=
  match k with
  | .source => (Fin.castAdd n 0, Fin.natAdd 2 e.1)
  | .target => (Fin.natAdd 2 e.1, Fin.castAdd n 1)
  | .first => (Fin.natAdd 2 e.1, Fin.natAdd 2 e.2)
  | .second => (Fin.natAdd 2 e.2, Fin.natAdd 2 e.1)

private def address {n : ℕ} (b : ℕ) (p : Fin n × Fin n) := (p.1.val * n + p.2.val) + b

private theorem address_lt {n : ℕ} (b : ℕ) (p : Fin n × Fin n) : address b p < b + n * n := by
  simpa [address, Nat.add_comm b] using Nat.add_lt_add_left (List.mul_add_lt_sq p.1.isLt p.2.isLt) b

/-- Read one entry, shift its vertex indices and orient it as a matrix coordinate. -/
@[expose] def MatrixSegment.readCoords : MatrixSegment → Code .standard 12
  | .source => ram[ row ← #0; col ← *cur; col ← two + col; cur ← cur + one ]
  | .target => ram[ row ← *cur; row ← two + row; col ← #1; cur ← cur + one ]
  | .first => ram[ row ← *cur; row ← two + row; cur ← cur + one;
      col ← *cur; col ← two + col; cur ← cur + one ]
  | .second => ram[ col ← *cur; col ← two + col; cur ← cur + one;
      row ← *cur; row ← two + row; cur ← cur + one ]

/-- Read one sparse entry and set its row-major matrix word. -/
@[expose] def MatrixSegment.markBody (k : MatrixSegment) : Code .standard 12 :=
  .seq k.readCoords (ram[ row ← row * pitch; row ← row + col; row ← row + base; *row ← one ])

private def bodyCost : MatrixSegment → ℕ
  | .source | .target => 8
  | .first | .second => 10

private def Frame (d e : Data 12) : Prop :=
  ∀ j, j ≠ cur → j ≠ row → j ≠ col → e.regs j = d.regs j

private theorem readCoords_exec {w n : ℕ} (k : MatrixSegment) (e : Fin n × Fin n) (d : Data 12)
    (ho : d.regs one = 1) (ht : d.regs two = 2)
    (hi : Block.HoldsList (d.regs cur) (words k e) d.mem)
    (hf : Fits w (d.regs cur + (words k e).length)) (hn : Fits w (2 + n)) :
    ∃ z, Exec w k.readCoords d z (bodyCost k - 4) ∧
      z.regs row = (coords k e).1.val ∧ z.regs col = (coords k e).2.val ∧
      z.regs cur = d.regs cur + (words k e).length ∧ z.mem = d.mem ∧ Frame d z := by
  have h₁ := hn.of_le (by omega : 2 + e.1.val ≤ 2 + n)
  have h₂ := hn.of_le (by omega : 2 + e.2.val ≤ 2 + n)
  have hw1 := hn.of_le (by omega : 1 ≤ 2 + n)
  cases k <;> simp only [words, List.length_cons, List.length_nil] at hi hf ⊢
  all_goals
    obtain ⟨ha, hb⟩ := Block.holdsList_cons_iff.mp hi
    try obtain ⟨hb, _⟩ := Block.holdsList_cons_iff.mp hb
    have hinc := hf.of_le (by omega : d.regs cur + 1 ≤ _)
    wram_exec [MatrixSegment.readCoords, bodyCost, ho, ht, ha, hb, h₁, h₂, hw1, hinc, hf]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [coords, ht, ha, hb]; rfl
    · wram_simp [coords, ht, ha, hb]; rfl
    · wram_simp [ho, Nat.add_assoc]
    · wram_simp
    · intro j hj hr hc
      wram_simp [hj, hr, hc]

private theorem markBody_exec {w n b : ℕ} (k : MatrixSegment) (e : Fin n × Fin n) (d : Data 12)
    (hb : d.regs base = b) (hp : d.regs pitch = 2 + n)
    (ho : d.regs one = 1) (ht : d.regs two = 2)
    (hi : Block.HoldsList (d.regs cur) (words k e) d.mem)
    (hf : Fits w (d.regs cur + (words k e).length)) (hw : Fits w (b + (2 + n) * (2 + n))) :
    ∃ z, Exec w k.markBody d z (bodyCost k) ∧
      z.regs cur = d.regs cur + (words k e).length ∧
      z.mem = Function.update d.mem (address b (coords k e)) 1 ∧ Frame d z := by
  have hd : Fits w (2 + n) := hw.of_le (by nlinarith)
  obtain ⟨a, ha, hr, hc, hu, hm, hfr⟩ := readCoords_exec k e d ho ht hi hf hd
  have hp' := (hfr pitch (by decide) (by decide) (by decide)).trans hp
  have hb' := (hfr base (by decide) (by decide) (by decide)).trans hb
  have ho' := (hfr one (by decide) (by decide) (by decide)).trans ho
  have hfit := hw.of_le (Nat.le_of_lt (address_lt b (coords k e)))
  unfold address at hfit
  have hf' := hfit.of_le (by omega : (coords k e).1.val * (2 + n) + (coords k e).2.val ≤ _)
  have hf'' := hf'.of_le (by omega : (coords k e).1.val * (2 + n) ≤ _)
  let c : Code .standard 12 := ram[ row ← row * pitch; row ← row + col; row ← row + base;
    *row ← one ]
  have hs : ∃ z, Exec w c a z 4 ∧
      z.regs cur = a.regs cur ∧ z.mem = Function.update a.mem (address b (coords k e)) 1 ∧
      Frame a z := by
    wram_exec [c, hr, hc, hp', hb', ho', hf', hf'', hfit]
    refine ⟨?_, ?_, ?_⟩
    · wram_simp
    · wram_simp [address, hr, hp', hc, hb', ho']
    · intro j _ hj _
      wram_simp [hj]
  obtain ⟨z, hz, hzcur, hzmem, hzregs⟩ := hs
  refine ⟨z, ?_, hzcur.trans hu, hm ▸ hzmem,
    fun j h₁ h₂ h₃ => (hzregs j h₁ h₂ h₃).trans (hfr j h₁ h₂ h₃)⟩
  have hcst : bodyCost k - 4 + 4 = bodyCost k := by cases k <;> decide
  exact hcst ▸ ha.seq hz

/-- Stream all entries up to the exclusive end of this segment. -/
@[expose] def MatrixSegment.mark (k : MatrixSegment) : Code .standard 12 :=
  .loop (.lt cur k.endReg) k.markBody

private def paint (L : List ℕ) (mem : ℕ → ℕ) : ℕ → ℕ := fun a => if a ∈ L then 1 else mem a

private theorem markSegment_exec {w n b : ℕ} (k : MatrixSegment) (L : List (Fin n × Fin n))
    (d : Data 12) (hb : d.regs base = b) (hp : d.regs pitch = 2 + n)
    (ho : d.regs one = 1) (ht : d.regs two = 2)
    (hs : d.regs k.endReg = d.regs cur + (L.flatMap (words k)).length)
    (hi : Block.HoldsList (d.regs cur) (L.flatMap (words k)) d.mem)
    (hsep : b + (2 + n) * (2 + n) ≤ d.regs cur)
    (hf : Fits w (d.regs k.endReg)) (hw : Fits w (b + (2 + n) * (2 + n))) :
    ∃ z, Exec w k.mark d z ((bodyCost k + 2) * L.length + 2) ∧
      z.regs cur = d.regs k.endReg ∧
      z.mem = paint (L.map (fun e => address b (coords k e))) d.mem ∧ Frame d z := by
  induction L generalizing d with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, Nat.add_zero] at hs
    have hcond : ¬(Cond.lt cur k.endReg).Holds d := by simp [hs]
    exact ⟨d, by simpa [MatrixSegment.mark] using Exec.loop_exit (body := k.markBody) hcond,
      hs.symm, by funext j; simp [paint], fun _ _ _ _ => rfl⟩
  | cons e L ih =>
    simp only [List.flatMap_cons, List.length_append] at hs hi
    obtain ⟨he, htail⟩ := Block.holdsList_append_iff.mp hi
    have hlen : 0 < (words k e).length := by cases k <;> simp [words]
    have hcond : (Cond.lt cur k.endReg).Holds d := by change _ < _; omega
    obtain ⟨a, ha, hcur, hm, hfr⟩ := markBody_exec k e d hb hp ho ht he
      (hf.of_le (by omega)) hw
    have hstop := hfr k.endReg (by cases k <;> decide) (by cases k <;> decide)
      (by cases k <;> decide)
    have hsep' : b + (2 + n) * (2 + n) ≤ a.regs cur := by omega
    have hadd := address_lt b (coords k e)
    have htail' : Block.HoldsList (a.regs cur) (L.flatMap (words k)) a.mem := by
      rw [hcur]
      apply htail.frame
      intro j hj _
      rw [hm, Function.update_of_ne (by omega)]
    obtain ⟨z, hz, hend, hmem, hregs⟩ := ih a
      ((hfr base (by decide) (by decide) (by decide)).trans hb)
      ((hfr pitch (by decide) (by decide) (by decide)).trans hp)
      ((hfr one (by decide) (by decide) (by decide)).trans ho)
      ((hfr two (by decide) (by decide) (by decide)).trans ht)
      (by omega) htail' hsep' (hstop ▸ hf)
    refine ⟨z, ?_, hend.trans hstop, ?_,
      fun j h₁ h₂ h₃ => (hregs j h₁ h₂ h₃).trans (hfr j h₁ h₂ h₃)⟩
    · have hticks : (bodyCost k + 2) * (e :: L).length + 2 =
          bodyCost k + ((bodyCost k + 2) * L.length + 2) + 2 := by
        rw [List.length_cons, Nat.mul_succ]
        omega
      rw [hticks]
      exact Exec.loop_iter hcond ha hz
    · rw [hmem, hm]
      funext j
      simp only [paint, List.map_cons, List.mem_cons]
      by_cases h : j = address b (coords k e) <;>
        by_cases h' : j ∈ L.map (fun e => address b (coords k e)) <;> simp [h, h']

private def entries {n : ℕ} (T : ExchTables (Fin n)) : MatrixSegment → List (Fin n × Fin n)
  | .source => T.sources.map fun i => (i, i)
  | .target => T.sinks.map fun i => (i, i)
  | .first => T.arcs₁
  | .second => T.arcs₂

private def inputReg : MatrixSegment → Fin 12
  | .source => cur | .target => 2 | .first => 3 | .second => 4

private def edges {n : ℕ} (T : ExchTables (Fin n)) (k : MatrixSegment) :=
  (entries T k).map (coords k)

/-- Four consecutive input segments follow the matrix in memory. Registers 1–5 contain their
five boundaries. Source and sink segments contain one original vertex index per entry. Each
exchange segment stores the unshifted removed/added pair in that order, including matroid two. -/
structure MatrixInput {n : ℕ} (w b : ℕ) (T : ExchTables (Fin n)) (d : Data 12) : Prop where
  /-- Starting address of the output matrix. -/
  base : d.regs 0 = b
  /-- Number of rows and columns including the virtual endpoints. -/
  pitch : d.regs 6 = 2 + n
  /-- Constants one, two and zero. -/
  constants : d.regs 7 = 1 ∧ d.regs 8 = 2 ∧ d.regs 11 = 0
  /-- The first input word is beyond the matrix. -/
  disjoint : b + (2 + n) * (2 + n) ≤ d.regs 1
  /-- All pointers through the exclusive input end fit the word width. -/
  fits : Fits w (d.regs 5)
  /-- Length of the source segment. -/
  sourceEnd : d.regs 2 = d.regs 1 + T.sources.length
  /-- Length of the sink segment. -/
  targetEnd : d.regs 3 = d.regs 2 + T.sinks.length
  /-- Length of the first exchange segment, in words. -/
  firstEnd : d.regs 4 = d.regs 3 + 2 * T.arcs₁.length
  /-- Length of the second exchange segment, in words. -/
  secondEnd : d.regs 5 = d.regs 4 + 2 * T.arcs₂.length
  /-- Raw source indices. -/
  sources : Block.HoldsList (d.regs 1) (T.sources.map Fin.val) d.mem
  /-- Raw sink indices. -/
  sinks : Block.HoldsList (d.regs 2) (T.sinks.map Fin.val) d.mem
  /-- Raw pairs accepted by the first matroid. -/
  first : Block.HoldsList (d.regs 3) (T.arcs₁.flatMap fun e => [e.1.val, e.2.val]) d.mem
  /-- Raw pairs accepted by the second matroid. -/
  second : Block.HoldsList (d.regs 4) (T.arcs₂.flatMap fun e => [e.1.val, e.2.val]) d.mem

private theorem seg_layout {w n b : ℕ} {T : ExchTables (Fin n)} {d : Data 12}
    (h : MatrixInput w b T d) (k : MatrixSegment) :
    let L := (entries T k).flatMap (words k)
    d.regs k.endReg = d.regs (inputReg k) + L.length ∧
    b + (2 + n) * (2 + n) ≤ d.regs (inputReg k) ∧ Fits w (d.regs k.endReg) ∧
    Block.HoldsList (d.regs (inputReg k)) L d.mem := by
  obtain ⟨_, _, _, hdis, hf, s, t, f, g, hs, ht, ha, hb⟩ := h
  have len (l : List (Fin n × Fin n)) :
      (l.flatMap fun e => [e.1.val, e.2.val]).length = 2 * l.length := by
    simp [List.length_flatMap, Nat.mul_comm]
  cases k <;> simp only [entries, words, MatrixSegment.endReg, inputReg, List.flatMap_map,
    ← List.map_eq_flatMap, List.length_map, len]
  · exact ⟨s, hdis, hf.of_le (by omega), hs⟩
  · exact ⟨t, by omega, hf.of_le (by omega), ht⟩
  · exact ⟨f, by omega, hf.of_le (by omega), ha⟩
  · exact ⟨g, by omega, hf, hb⟩

private structure Partial {n : ℕ} (b : ℕ) (d : Data 12) (pos : ℕ)
    (arcs : List (Fin (2 + n) × Fin (2 + n))) (z : Data 12) : Prop where
  regs : Frame d z
  cursor : z.regs cur = pos
  mem : z.mem = paint (arcs.map (address b)) (clear d.mem b ((2 + n) * (2 + n)))

private theorem advance {w n b : ℕ} {T : ExchTables (Fin n)} {d z : Data 12}
    (h : MatrixInput w b T d) (k : MatrixSegment) {arcs : List (Fin (2 + n) × Fin (2 + n))}
    (p : Partial b d (d.regs (inputReg k)) arcs z) :
    ∃ a, Exec w k.mark z a ((bodyCost k + 2) * (entries T k).length + 2) ∧
      Partial b d (d.regs k.endReg) (arcs ++ edges T k) a := by
  obtain ⟨hl, hsep, hf, hi⟩ := seg_layout h k
  have hzstop := p.regs k.endReg (by cases k <;> decide) (by cases k <;> decide)
    (by cases k <;> decide)
  have hcur := p.cursor
  have hw : Fits w (b + (2 + n) * (2 + n)) := hf.of_le (by omega)
  have hi' : Block.HoldsList (z.regs cur) ((entries T k).flatMap (words k)) z.mem := by
    rw [hcur]
    apply hi.frame
    intro j hj _
    have hnot : j ∉ arcs.map (address b) := by
      intro hj'
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj'
      exact (Nat.not_le_of_lt (address_lt b a)) (hsep.trans hj)
    rw [p.mem]
    simp [paint, hnot, clear, Nat.not_lt_of_ge (hsep.trans hj)]
  obtain ⟨a, ha, hend, hmem, hr⟩ := markSegment_exec k (entries T k) z
    ((p.regs _ (by decide) (by decide) (by decide)).trans h.base)
    ((p.regs _ (by decide) (by decide) (by decide)).trans h.pitch)
    ((p.regs _ (by decide) (by decide) (by decide)).trans h.constants.1)
    ((p.regs _ (by decide) (by decide) (by decide)).trans h.constants.2.1)
    (by omega) hi' (hcur ▸ hsep) (hzstop ▸ hf) hw
  refine ⟨a, ha, ⟨fun j h₁ h₂ h₃ => (hr j h₁ h₂ h₃).trans (p.regs j h₁ h₂ h₃),
    hend.trans hzstop, ?_⟩⟩
  rw [hmem, p.mem, List.map_append]
  funext j
  simp only [paint, List.mem_append, edges, List.map_map, Function.comp_def]
  split_ifs <;> grind

/-- Clear the dense output matrix before marking its accepted arcs. -/
@[expose] def buildMatrix.prepare : Code .standard 12 :=
  .seq (ram[ col ← pitch * pitch; col ← base + col; row ← base ]) (zeroFill row col zero one)

private theorem prepare_exec {w n b : ℕ} {T : ExchTables (Fin n)} {d : Data 12}
    (h : MatrixInput w b T d) :
    ∃ z, Exec w buildMatrix.prepare d z (4 * ((2 + n) * (2 + n)) + 5) ∧
      Partial (n := n) b d (d.regs cur) [] z := by
  have hw := h.fits.of_le (by have := h.sourceEnd; have := h.targetEnd; have := h.firstEnd
                              have := h.secondEnd; have := h.disjoint
                              omega : b + (2 + n) * (2 + n) ≤ _)
  have hs := hw.of_le (by omega : (2 + n) * (2 + n) ≤ _)
  have hx : ∃ a, Exec w (ram[ col ← pitch * pitch; col ← base + col; row ← base ]) d a 3 ∧
      a.regs row = b ∧ a.regs col = b + (2 + n) * (2 + n) ∧ a.mem = d.mem ∧
      ∀ j, j ≠ row → j ≠ col → a.regs j = d.regs j := by
    wram_exec [h.pitch, h.base, hs, hw]
    refine ⟨?_, ?_, ?_, ?_⟩
    · wram_simp [h.base]
    · wram_simp [h.pitch, h.base]
    · wram_simp
    · intro j hr hc
      wram_simp [hr, hc]
  obtain ⟨a, ha, hr, hc, hm, hf⟩ := hx
  have hz := zeroFill_exec (w := w) (x := a) (cur := row) (stop := col)
    (zero := zero) (one := one) (by decide) (by decide) (by decide)
    ((hf _ (by decide) (by decide)).trans h.constants.2.2)
    ((hf _ (by decide) (by decide)).trans h.constants.1) (by omega) (hc ▸ hw)
  have hrun := ha.seq hz
  have hclock : 3 + (4 * (a.regs col - a.regs row) + 2) = 4 * ((2 + n) * (2 + n)) + 5 := by
    rw [hr, hc, Nat.add_sub_cancel_left]
    omega
  rw [hclock] at hrun
  refine ⟨_, hrun, ⟨?_, ?_, ?_⟩⟩
  · intro j _ hj hc
    simpa [Function.update_of_ne hj] using hf j hj hc
  · simpa [cur, row] using hf cur (by decide) (by decide)
  · funext j
    simp [hr, hc, hm, paint]

/-- Clear the whole dense matrix, then stream the four sparse exchange-table segments into it.
Register 0 holds the base, 1–5 the input boundaries, 6 the dimension, and 7, 8, 11 the
constants one, two and zero. Registers 9 and 10 are scratch. -/
@[expose] def buildMatrix : Code .standard 12 :=
  .seq buildMatrix.prepare (.seq (MatrixSegment.mark .source) (.seq (MatrixSegment.mark .target)
    (.seq (MatrixSegment.mark .first) (MatrixSegment.mark .second))))

private def allEdges {n : ℕ} (T : ExchTables (Fin n)) :=
  ((edges T .source ++ edges T .target) ++ edges T .first) ++ edges T .second

private theorem cap_eq {n : ℕ} (T : ExchTables (Fin n)) (u v : Fin (2 + n)) :
    (searchNetwork T).cap u v = if (u, v) ∈ allEdges T then 1 else 0 := by
  have hne (a : Fin 2) (i : Fin n) : Fin.castAdd n a ≠ Fin.natAdd 2 i := by
    change finSumFinEquiv (.inl a : Fin 2 ⊕ Fin n) ≠ finSumFinEquiv (.inr i)
    exact finSumFinEquiv.injective.ne (by simp)
  have hne' (i : Fin n) (a : Fin 2) : Fin.natAdd 2 i ≠ Fin.castAdd n a := (hne a i).symm
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
  rcases u with a | i <;> rcases v with a' | j
  case' inl.inr => by_cases ha : a = 0 <;> by_cases hj : j ∈ T.sources
  case' inr.inl => by_cases ha : a' = 1 <;> by_cases hi : i ∈ T.sinks
  case' inr.inr => by_cases h₁ : (i, j) ∈ T.arcs₁ <;> by_cases h₂ : (j, i) ∈ T.arcs₂
  all_goals try have hrev := Ne.symm ha
  all_goals simp [searchNetwork, allEdges, edges, entries, coords, Prod.ext_iff,
    ExchTables.src, ExchTables.tgt, ExchTables.arc, *]

private theorem address_injective {N : ℕ} (b : ℕ) :
    Function.Injective (address (n := N) b) := by
  intro p q h
  apply Prod.ext_iff.mpr
  exact List.fin_mul_add_inj.mp (Nat.add_right_cancel (show _ + b = _ + b from h))

/-- From arbitrary initial matrix contents, the builder produces exactly the unit-capacity
network searched by dense BFS. It preserves all memory outside the matrix. Clearing costs
four instructions per matrix cell, streaming an endpoint costs ten, and streaming a pair
costs twelve, with thirteen further instructions for setup and loop exits. -/
theorem buildMatrix_exec {n w b : ℕ} (T : ExchTables (Fin n)) (d : Data 12)
    (h : MatrixInput w b T d) :
    ∃ z, Exec w buildMatrix d z
        (4 * (2 + n) ^ 2 + 10 * (T.sources.length + T.sinks.length) +
          12 * (T.arcs₁.length + T.arcs₂.length) + 13) ∧
      z.regs 1 = d.regs 5 ∧
      (∀ u v, z.mem (b + u.val * (2 + n) + v.val) = (searchNetwork T).cap u v) ∧
      ∀ a, a < b ∨ b + (2 + n) ^ 2 ≤ a → z.mem a = d.mem a := by
  obtain ⟨a, ha, pa⟩ := prepare_exec h
  obtain ⟨c, hc, pc⟩ := advance h .source pa
  obtain ⟨e, he, pe⟩ := advance h .target pc
  obtain ⟨f, hf, pf⟩ := advance h .first pe
  obtain ⟨z, hz, pz⟩ := advance h .second pf
  refine ⟨z, ?_, pz.cursor, ?_, ?_⟩
  · have ht := ha.seq (hc.seq (he.seq (hf.seq hz)))
    unfold buildMatrix
    convert ht using 1
    simp [entries, bodyCost, Nat.pow_two]
    omega
  · intro u v
    let i := (u, v)
    have hm : b + u.val * (2 + n) + v.val = address b i := by dsimp [i, address]; omega
    rw [hm, pz.mem, cap_eq]
    change paint (([] ++ _ ++ _ ++ _ ++ _).map (address b)) _ (address b i) = _
    simp only [List.nil_append]
    change (if address b i ∈ (allEdges T).map (address b) then 1 else
      clear d.mem b ((2 + n) * (2 + n)) (address b i)) = if i ∈ allEdges T then 1 else 0
    have hin : address b i ∈ (allEdges T).map (address b) ↔ i ∈ allEdges T :=
      List.mem_map_of_injective (address_injective b)
    have hzero : clear d.mem b ((2 + n) * (2 + n)) (address b i) = 0 :=
      clear_of_owns ⟨by simp [address], address_lt b i⟩
    simp only [hin, hzero]
  · intro j hj
    rw [pz.mem]
    have hnot : ∀ (arcs : List (Fin (2 + n) × Fin (2 + n))), j ∉ arcs.map (address b) := by
      intro arcs hj'
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj'
      have := address_lt b a
      simp only [Nat.pow_two] at hj
      have hb : b ≤ address b a := by simp [address]
      omega
    simp only [paint, hnot _, ↓reduceIte]
    apply clear_of_not_owns
    change ¬ (b ≤ j ∧ j < b + (2 + n) * (2 + n))
    rw [Nat.pow_two] at hj
    omega

/-- Materializing the actual solver tables takes at most a quadratic number of host
instructions. This includes initialization and all accepted endpoints and pairs. The
independence tests that produced the input tables are charged separately. -/
theorem buildMatrix_exchTables {n w b : ℕ} (indep₁ indep₂ : Finset (Fin n) → Bool)
    (I : Finset (Fin n)) (d : Data 12) :
    let T := exchTables indep₁ indep₂ (List.finRange n) I
    MatrixInput w b T d →
      ∃ z, ExecWithin w buildMatrix d z (4 * (2 + n) ^ 2 + 20 * n + 24 * n ^ 2 + 13) ∧
        (∀ u v, z.mem (b + u.val * (2 + n) + v.val) = (searchNetwork T).cap u v) ∧
        ∀ a, a < b ∨ b + (2 + n) ^ 2 ≤ a → z.mem a = d.mem a := by
  intro T h
  obtain ⟨z, hz, _, hm, hf⟩ := buildMatrix_exec T d h
  have hl (p : Fin n → Bool) : ((List.finRange n).filter p).length ≤ n := by
    simpa using List.length_filter_le p (List.finRange n)
  have hp : (exchPairs (List.finRange n) I).length ≤ n ^ 2 := by
    rw [length_exchPairs, Nat.pow_two]
    exact Nat.mul_le_mul (hl _) (hl _)
  have h₁ : T.sources.length ≤ n := (List.length_filter_le _ _).trans (hl _)
  have h₂ : T.sinks.length ≤ n := (List.length_filter_le _ _).trans (hl _)
  have h₃ : T.arcs₁.length ≤ n ^ 2 := (List.length_filter_le _ _).trans hp
  have h₄ : T.arcs₂.length ≤ n ^ 2 := (List.length_filter_le _ _).trans hp
  exact ⟨z, ⟨_, by omega, hz⟩, hm, hf⟩

end Cslib.Algorithms.WordRAM.MatroidIntersection
