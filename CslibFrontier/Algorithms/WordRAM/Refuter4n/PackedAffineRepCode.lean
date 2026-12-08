/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedSearchCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedAffineRep
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# Word-RAM code for the children search and the affine representation of the `4n - 9d` refuter

Standard-basis Word-RAM routines for the children search `pGetChildren`, the evaluation oracle
`pEvaluateAux` and the affine representation `pFindAffineRep` of the packed step `pApplyStep` on the
memory image `Stored` of a packed state, each with an execution theorem in the library's
Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). This file continues
`PackedSearchCode` (issue `#4322`, Milestone 4); it claims no running time for a step or for the
refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.childCode`, `childTest`: a child of a name as a number below
  `N + E`, and the test of such a number.
* `Cslib.Algorithms.WordRAM.Refuter4n.childOfCode`: the child of a code.
* `Cslib.Algorithms.WordRAM.Refuter4n.evalAuxTime`: the instruction bound of the evaluation oracle
  of the affine representation.
* `Cslib.Algorithms.WordRAM.Refuter4n.evalAuxCode`: the evaluation oracle `pEvaluateAux` for a unit
  assignment on the image (scratch copy of its rows, then `XORSATDense.elimCode`), a fixed
  `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.childrenCode`: the first two children of a name
  (`pGetChildren`) on the image, a fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.findAffineRepCode`, `findAffineRepTime`: the affine
  representation `pFindAffineRep` on the image (`N + 1` calls of `evalAuxCode`), a fixed
  `Code .standard 32`, and its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_childrenCode`: `childrenCode` leaves the codes of the
  first and the second child (or `N + E`) within `61 (N + E) + 21` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_evalAuxCode`: `evalAuxCode` leaves
  `pEvaluateAux N E a P (· == y)` within `evalAuxTime N E` instructions, writing only its scratch
  window.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_findAffineRepCode`: `findAffineRepCode` leaves the
  constant and the mask of `pFindAffineRep N E a P` within `findAffineRepTime N E` instructions,
  writing only the scratch window of the oracle.

Supporting lemmas, not results: `map_childCode_pGetChildren` (the coded children are the hits of
`childTest` below `N + E`), `childCode_lt` and `childOfCode_childCode` (child codes are below
`N + E` and decode back to the child; the later step programs use them) and `pEvaluateAux_eq_N`
(the constant assignment as the unit assignment of `N`). The scratch window of the oracle starts at
`top`, the first address past the image (`Layout.top`), so
`Stored.of_eq_below` of `PackedCode` keeps the image while it is written.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Algorithms.WordRAM.XORSATDense

/-! ### The children search

The children of `p` (`pGetChildren`) are coded as numbers below `N + E`: the gate `J` as `J` and
the equation `e` as `N + e` (`childCode`). In this coding they are the hits of one scan over
`K < N + E` with the test `childTest` (`map_childCode_pGetChildren`), so the first child is the
first hit, and the second child is the first hit other than the first child. -/

/-- The code of a child: the gate `J` is `J`, the equation `e` is `N + e`. -/
@[expose] def childCode (N : ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl J => J
  | .inr e => N + e

/-- Whether the code `K` is a child of `p`: a gate reading `p` (`rowReads`), or an alive equation
with the term `p`, the two tests of `pGetChildren`. -/
@[expose] def childTest (N p : ℕ) (P : PackedState) (K : ℕ) : Bool :=
  if K < N then P.gates.testBit K && rowReads (P.gateRows.getD K ⟨0, 0, 0⟩) p
  else (P.eqnRows.getD (K - N) 0).testBit (N + 1) && (P.eqnRows.getD (K - N) 0).testBit p

/-- **The children as one scan**: their codes are the hits of `childTest` below `N + E`, in
order. -/
theorem map_childCode_pGetChildren (N E p : ℕ) (P : PackedState) :
    (pGetChildren N E p P).map (childCode N) = (List.range (N + E)).filter (childTest N p P) := by
  have hg : ∀ l : List ℕ, (∀ K ∈ l, K < N) →
      (l.filterMap (fun J => if P.gates.testBit J && rowReads (P.gateRows.getD J ⟨0, 0, 0⟩) p
        then some (Sum.inl J) else none)).map (childCode N) = l.filter (childTest N p P) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha : a < N := hl a List.mem_cons_self
      have ht : childTest N p P a =
          (P.gates.testBit a && rowReads (P.gateRows.getD a ⟨0, 0, 0⟩) p) := by
        simp only [childTest, ha, ↓reduceIte]
      have ih' := ih fun K hK => hl K (List.mem_cons_of_mem a hK)
      rw [List.filterMap_cons, List.filter_cons, ht]
      by_cases hc : (P.gates.testBit a && rowReads (P.gateRows.getD a ⟨0, 0, 0⟩) p) = true
      · simp only [hc, ↓reduceIte, List.map_cons, childCode, ih']
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih']
  have he : ∀ l : List ℕ,
      (l.filterMap (fun e => if (P.eqnRows.getD e 0).testBit (N + 1) &&
        (P.eqnRows.getD e 0).testBit p then some (Sum.inr e) else none)).map (childCode N) =
        (l.map (N + ·)).filter (childTest N p P) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ht : childTest N p P (N + a) = ((P.eqnRows.getD a 0).testBit (N + 1) &&
          (P.eqnRows.getD a 0).testBit p) := by
        simp only [childTest, show ¬ N + a < N by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [List.filterMap_cons, List.map_cons, List.filter_cons, ht]
      by_cases hc : ((P.eqnRows.getD a 0).testBit (N + 1) &&
          (P.eqnRows.getD a 0).testBit p) = true
      · simp only [hc, ↓reduceIte, List.map_cons, childCode, ih]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih]
  unfold pGetChildren
  rw [List.map_append, List.range_add (n := N) (m := E), List.filter_append,
    hg _ fun K hK => List.mem_range.1 hK, he]

/-- The code of a child is below `N + E`. -/
theorem childCode_lt {N E p : ℕ} {P : PackedState} {c : ℕ ⊕ ℕ} (hc : c ∈ pGetChildren N E p P) :
    childCode N c < N + E := by
  have h : childCode N c ∈ (pGetChildren N E p P).map (childCode N) := List.mem_map_of_mem hc
  rw [map_childCode_pGetChildren] at h
  exact List.mem_range.1 (List.mem_of_mem_filter h)

/-- Decoding a child code: below `N` a gate, otherwise the equation `K - N`. -/
@[expose] def childOfCode (N K : ℕ) : ℕ ⊕ ℕ := if K < N then .inl K else .inr (K - N)

/-- Decoding recovers every child of `p`. -/
theorem childOfCode_childCode {N E p : ℕ} {P : PackedState} {c : ℕ ⊕ ℕ}
    (hc : c ∈ pGetChildren N E p P) : childOfCode N (childCode N c) = c := by
  cases c with
  | inl J =>
    have hJ : J < N := by
      unfold pGetChildren at hc
      rcases List.mem_append.1 hc with h | h
      · obtain ⟨K, hK, hKJ⟩ := List.mem_filterMap.1 h
        split_ifs at hKJ
        cases hKJ
        exact List.mem_range.1 hK
      · obtain ⟨K, -, hKJ⟩ := List.mem_filterMap.1 h
        split_ifs at hKJ
        cases hKJ
    simp [childOfCode, childCode, hJ]
  | inr e => simp [childOfCode, childCode]

/-- On `List.range M`, the first hit other than the first hit is the second hit. -/
private theorem head?_filter_ne_head (t : ℕ → Bool) (M : ℕ) :
    ((List.range M).filter fun K => (K != ((List.range M).find? t).getD M) && t K).head? =
      ((List.range M).filter t).tail.head? := by
  have hnd : ((List.range M).filter t).Nodup := List.nodup_range.filter t
  rw [← List.filter_filter (p := fun K => K != ((List.range M).find? t).getD M) (q := t),
    ← List.head?_filter]
  revert hnd
  generalize (List.range M).filter t = L
  intro hnd
  cases L with
  | nil => rfl
  | cons a rest =>
    have ha : a ∉ rest := (List.nodup_cons.1 hnd).1
    have hr : rest.filter (fun K => K != a) = rest :=
      List.filter_eq_self.2 fun x hx => by
        simp only [bne_iff_ne, ne_eq]
        rintro rfl
        exact ha hx
    simp [hr]

/-- Scratch registers of the equation branch of the child test and of the setup of the children
search. -/
private abbrev cA : Fin 32 := 1
private abbrev cV : Fin 32 := 2
private abbrev cS : Fin 32 := 3

open Reg in
/-- The equation branch of `childTest` for the code `Reg.scanIdx`: the alive flag and the term
`Reg.argB` of the equation word at `Reg.argD + Reg.scanIdx`. -/
private def eqnChildTest : Code .standard 32 := ram[
  cV ← argD + scanIdx; cV ← *cV; cS ← argN + wS; cS ← cV >>> cS; cS ← cS &&& wS;
  cA ← cV >>> argB; cA ← cA &&& wS; result ← cS &&& cA ]

/-- `childTest` of the code `Reg.scanIdx` for the name `Reg.argB`: the live-gate reader test
`gateReadsCode` below `Reg.argN`, the equation test of the table at `Reg.argD + Reg.argN` above. -/
private def childTestCode : Code .standard 32 :=
  .branch (.lt Reg.scanIdx Reg.argN) gateReadsCode eqnChildTest

open Reg in
/-- `childTest` of `Reg.scanIdx`, and `Reg.scanIdx` not the code in `Reg.argC`. -/
private def childTest₂ : Code .standard 32 :=
  .seq childTestCode (ram[ if scanIdx = argC then [ result ← #0 ] else [ result ← result ] ])

open Reg in
/-- The children search on the image, for the name `Reg.argB`: the gate mask, the two table bases
and the bound `N + E`; the scan of `childTest`, its first hit into `Reg.argC`; the scan of the
hits other than it (`exec_childrenCode`). -/
def childrenCode : Code .standard 32 :=
  .seq (ram[ cA ← #2; cA ← base + cA; argA ← *cA; cA ← #5; passBase ← base + cA;
    cA ← argN + argN; argD ← passBase + cA; passLen ← argN + numE ])
    (.seq (scanCode childTestCode) (.seq (ram[ argC ← wT ]) (scanCode childTest₂)))

private theorem exec_childTestCode {w b N E n p : ℕ} {P : PackedState} (x z : Data 32)
    (hm : z.mem = x.mem) (hlt : z.regs Reg.scanIdx < N + E) (ho : z.regs Reg.wS = 1)
    (hA : z.regs Reg.argA = P.gates) (hG : z.regs Reg.passBase = b + 5)
    (hD : z.regs Reg.argD = b + 5 + 2 * N) (hN : z.regs Reg.argN = N) (hp : z.regs Reg.argB = p)
    (hpN : p < N) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hgl : P.gateRows.length = N)
    (hel : P.eqnRows.length = E) (hgates : Fits w P.gates)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z', ExecWithin w childTestCode z z' 21 ∧ z'.mem = z.mem ∧
      z'.regs Reg.result = (childTest N p P (z.regs Reg.scanIdx)).toNat ∧
      ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
        i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i := by
  obtain ⟨K, hK⟩ : ∃ K, z.regs Reg.scanIdx = K := ⟨_, rfl⟩
  rw [hK] at hlt ⊢
  have hNw : Fits w (N + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine WP.exists_execWithin ?_
  unfold childTestCode
  by_cases hKN : K < N
  · have hrow : GateRowAt (b + 5) K (P.gateRows.getD K ⟨0, 0, 0⟩) z.mem := by
      rw [hm]; exact hI.gateRow (by omega)
    wram_exec * [hK, hN, hKN]
    wram_call (exec_gateReadsCode (G := b + 5) (K := K) (p := p) (gates := P.gates)
        (r := P.gateRows.getD K ⟨0, 0, 0⟩)) [hrow, hgates]
      with z' ⟨m, t, k⟩
    exact ⟨by omega, m, by rw [t]; simp only [childTest, hKN, ↓reduceIte], k⟩
  · have he : K - N < E := by omega
    have hv : z.mem (b + 5 + 2 * N + K) = P.eqnRows.getD (K - N) 0 := by
      rw [hm, show b + 5 + 2 * N + K = b + 5 + 3 * N + (K - N) by omega]
      exact hI.eqnRow (e := K - N) (by omega)
    have hfv := heq _ he
    have hb₁ := Bool.toNat_le ((P.eqnRows.getD (K - N) 0).testBit (N + 1))
    have hb₂ := Bool.toNat_le ((P.eqnRows.getD (K - N) 0).testBit p)
    have hb₃ := Bool.toNat_le ((P.eqnRows.getD (K - N) 0).testBit (N + 1) &&
      (P.eqnRows.getD (K - N) 0).testBit p)
    wram_exec * [hK, hN, hKN, eqnChildTest, hD, hp, ho, hv, Nat.shiftRight_and_one,
      Bool.toNat_and_toNat]
    refine ⟨rfl, by wram_simp [childTest, hKN], fun i hi => ?_⟩
    rcases hi with rfl | rfl | rfl | rfl | hi
    all_goals try (have := not_mem_lowRegs hi)
    all_goals wram_simp

/-- Register exceptions in the frame for `exec_childrenCode`. -/
abbrev childrenChanged : List (Fin 32) := [Reg.argA, Reg.argC, Reg.argD, Reg.passBase, Reg.passLen]

/-- **The children search on the memory image.** With the base address `b`, the name bound `N`, the
number `E` of equation words and a name `p < N` in `Reg.base`, `Reg.argN`, `Reg.numE` and
`Reg.argB`, for the image of `P` at `b` with `N` gate rows, a word-sized gate mask and `E`
word-sized equation words, `childrenCode` leaves the code (`childCode`) of the first child of `p` in
`Reg.argC` and that of the second child in `Reg.wT`, each `N + E` if there is no such child,
within `61 (N + E) + 21` instructions, at every width `w ≥ N + 2` at which `b + 5 + 3 N + E + 1`
fits. It keeps the memory and every register from `14` on except `Reg.argA`, `Reg.argC`, `Reg.argD`,
`Reg.passBase` and `Reg.passLen`. -/
theorem exec_childrenCode {w b N E n p : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hp : x.regs Reg.argB = p) (hpN : p < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hgl : P.gateRows.length = N) (hel : P.eqnRows.length = E) (hgates : Fits w P.gates)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ y, ExecWithin w childrenCode x y ((N + E) * 61 + 21) ∧ y.mem = x.mem ∧
      y.regs Reg.argC = (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) ∧
      y.regs Reg.wT =
        (((pGetChildren N E p P).map (childCode N)).tail.head?).getD (N + E) ∧
      Set.EqOn y.regs x.regs (keptRegs childrenChanged) := by
  set F := ((List.range (N + E)).find? (childTest N p P)).getD (N + E) with hF
  have hfirst : F = (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) := by
    rw [map_childCode_pGetChildren, List.head?_filter]
  refine WP.exists_execWithin ?_
  wram_exec * [childrenCode, hb, hN, hE, hI.gates]
  wram_call (exec_scanCode (T := 21) childTestCode (childTest N p P) (N := N + E))
    with y₁ ⟨m₁, r₁, F₁, -⟩
  · wram_exec * [F₁]
    wram_call (exec_scanCode (T := 24) childTest₂ (fun K => (K != F) && childTest N p P K)
        (N := N + E))
      with y₃ ⟨m₃, r₃, F₃, -⟩
    · refine ⟨by omega, by wram_simp [m₃, m₁], ?_,
        by rw [F₃, ← List.head?_filter, hF, head?_filter_ne_head, map_childCode_pGetChildren],
        fun {i} hm => ?_⟩
      · wram_simp [r₃ Reg.argC (by decide)]
        exact hfirst
      · rcases (show 14 ≤ i.val ∧ i ∉ childrenChanged from hm) with ⟨hi, hmem⟩
        simp only [childrenChanged, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
        rcases hmem with ⟨h₁, h₂, h₃, h₄, h₅⟩
        have := not_mem_lowRegs hi
        wram_simp [r₃ i hi, r₁ i hi]
    · intro z hm hr hlt ho
      wram_simp at hm
      refine WP.exists_execWithin ?_
      unfold childTest₂
      have hreg (r : Fin 32) (h14 : 14 ≤ r.val) (hC : r ≠ Reg.argC) :
          z.regs r = y₁.regs r := by
        rw [hr r h14]
        wram_simp
      have hc := exec_childTestCode (n := n) (p := p) x z (hm.trans m₁) hlt ho
        ((hreg _ (by decide) (by decide)).trans (by wram_simp [r₁ Reg.argA (by decide)]))
        ((hreg _ (by decide) (by decide)).trans (by wram_simp [r₁ Reg.passBase (by decide)]))
        ((hreg _ (by decide) (by decide)).trans (by
          wram_simp [r₁ Reg.argD (by decide)]
          omega))
        ((hreg _ (by decide) (by decide)).trans (by wram_simp [r₁ Reg.argN (by decide), hN]))
        ((hreg _ (by decide) (by decide)).trans (by wram_simp [r₁ Reg.argB (by decide), hp]))
        hpN hw haddr hI hgl hel hgates heq
      wram_call hc with z₁ ⟨tm₁, ts₁, tr₁⟩
      have hK₁ : z₁.regs Reg.scanIdx = z.regs Reg.scanIdx := tr₁ _ (.inl rfl)
      have hC₁ : z₁.regs Reg.argC = F :=
        (tr₁ _ (.inr (.inr (.inr (.inr (by decide)))))).trans
          ((hr _ (by decide)).trans (by wram_simp [← hF]))
      by_cases hKF : z.regs Reg.scanIdx = F
      · wram_exec * [hK₁, hC₁, hKF]
        refine ⟨by wram_simp [tm₁], ?_, fun i hi => ?_⟩
        · wram_simp
          simp [hKF]
        · rcases hi with rfl | rfl | rfl | rfl | hi
          all_goals try (have := not_mem_lowRegs hi)
          all_goals wram_simp [tr₁]
      · wram_exec * [hK₁, hC₁, hKF, ts₁]
        refine ⟨by wram_simp [tm₁], ?_, fun i hi => ?_⟩
        · wram_simp [ts₁]
          simp [bne_iff_ne.mpr hKF]
        · rcases hi with rfl | rfl | rfl | rfl | hi
          all_goals try (have := not_mem_lowRegs hi)
          all_goals wram_simp [tr₁]
  · intro z hm hr hlt ho
    exact exec_childTestCode (n := n) (p := p) x z hm hlt ho
      ((hr _ (by decide)).trans (by wram_simp))
      ((hr _ (by decide)).trans (by wram_simp))
      ((hr _ (by decide)).trans (by wram_simp; omega))
      ((hr _ (by decide)).trans (by wram_simp [hN]))
      ((hr _ (by decide)).trans (by wram_simp [hp]))
      hpN hw haddr hI hgl hel hgates heq

/-! ### The evaluation oracle of the affine representation

`pEvaluateAux N E a P val` runs the packed elimination `XORSATDense.cols` on the rows `auxWords`.
For the unit assignments `val = (· == y)` (`y = N`: no parameter is set), these rows are one filter
over the codes `K < E + N` (`auxRow`: the alive equation words below their alive flag, then the rows
of the parameters) followed by the row of `a`. The code copies them into a scratch window at
`Z = top` (`Layout.top`, `b + 5 + 3 N + E + n + 2 N`), after the pair records when there are at most
`N` of them (as under `Rep`), and calls the elimination routine `XORSATDense.elimCode` on that
window. -/

/-- Row `K` of the oracle for the unit assignment of `y`: the alive equation word `K` below its
alive flag for `K < E`, and the row of the parameter `K - E` otherwise. -/
private def auxRow (N E y : ℕ) (P : PackedState) (K : ℕ) : Option ℕ :=
  if K < E then eqnAuxRow N P K else paramAuxRow N P (fun j => j == y) (K - E)

/-- **The rows of the oracle as one filter**, for the unit assignment of `y`. -/
private theorem auxWords_eq_filterMap (N E a y : ℕ) (P : PackedState) :
    auxWords N E a P (fun j => j == y) =
      (List.range (E + N)).filterMap (auxRow N E y P) ++ [unitWord N a false] := by
  unfold auxWords
  rw [List.range_add (n := E) (m := N), List.filterMap_append, List.filterMap_map]
  congr 2
  · exact List.filterMap_congr rfl fun K hK => by
      simp only [auxRow, List.mem_range.1 hK, ↓reduceIte]
  · congr 1
    funext p
    simp only [Function.comp_apply, auxRow, show ¬ E + p < E by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

/-- The constant of the oracle does not see the unit assignment of `N`. -/
theorem pEvaluateAux_eq_N (N E a : ℕ) (P : PackedState) :
    pEvaluateAux N E a P (fun j => j == N) = pEvaluateAux N E a P (fun _ => false) := by
  have h : auxWords N E a P (fun j => j == N) = auxWords N E a P (fun _ => false) := by
    unfold auxWords
    have hc : (List.range N).filterMap (paramAuxRow N P (fun j => j == N)) =
        (List.range N).filterMap (paramAuxRow N P (fun _ => false)) :=
      List.filterMap_congr rfl fun p hp => by
        simp only [paramAuxRow,
          show (p == N) = false from beq_eq_false_iff_ne.2 (List.mem_range.1 hp).ne]
    rw [hc]
  rw [pEvaluateAux, pEvaluateAux, h]

/-- Loop index. -/
private abbrev eK : Fin 32 := 0
/-- Number of rows written. -/
private abbrev eW : Fin 32 := 1
/-- A word. -/
private abbrev eV : Fin 32 := 2
/-- A bit. -/
private abbrev eB : Fin 32 := 3
/-- An address. -/
private abbrev eA : Fin 32 := 4
/-- A parameter. -/
private abbrev eP : Fin 32 := 5
/-- Constant one. -/
private abbrev eOne : Fin 32 := 6
/-- The mask `2 ^ (N + 1) - 1`. -/
private abbrev eMask : Fin 32 := 7
/-- The word `2 ^ N`. -/
private abbrev eTwoN : Fin 32 := 8
/-- The alive bit `N + 1`. -/
private abbrev eN1 : Fin 32 := 9
/-- Base of the equation table. -/
private abbrev eQ : Fin 32 := 10
/-- Base of the scratch window. -/
private abbrev eZ : Fin 32 := 11
/-- Loop bound `E + N`; the answer of the elimination. -/
private abbrev eLim : Fin 32 := 12
/-- The parameter mask. -/
private abbrev ePar : Fin 32 := 13

open Reg in
/-- Row `eK` of the oracle (`auxRow`) for the unit assignment of `Reg.argC`, appended to the
window at `eZ` when present. -/
private def auxBody : Code .standard 32 := ram[
  if eK < numE then [
    eA ← eQ + eK; eV ← *eA; eB ← eV >>> eN1; eB ← eB &&& eOne;
    if eB = eOne then [ eV ← eV &&& eMask; eA ← eZ + eW; *eA ← eV; eW ← eW + eOne ]
    else [ eW ← eW ] ]
  else [
    eP ← eK - numE; eB ← ePar >>> eP; eB ← eB &&& eOne;
    if eB = eOne then [ eV ← eOne <<< eP;
      if eP = argC then [ eV ← eV ||| eTwoN ] else [ eV ← eV ];
      eA ← eZ + eW; *eA ← eV; eW ← eW + eOne ]
    else [ eW ← eW ] ];
  eK ← eK + eOne ]

open Reg in
/-- The constants, the table and window bases, the parameter mask and the bound. -/
private def auxStart : Code .standard 32 := ram[
  eQ ← argN + argN; eQ ← eQ + argN; eQ ← base + eQ; eA ← #5; eQ ← eQ + eA;
  eZ ← eQ + numE; eZ ← eZ + numIn; eZ ← eZ + argN; eZ ← eZ + argN;
  eOne ← #1; eN1 ← argN + eOne; eTwoN ← eOne <<< argN; eMask ← eOne <<< eN1;
  eMask ← eMask - eOne; ePar ← *base; eLim ← numE + argN; eK ← #0; eW ← #0 ]

open Reg in
/-- The row of `Reg.argQ`, then the arguments of the elimination: `N`, the number of rows, the
window. -/
private def auxLast : Code .standard 32 := ram[
  eV ← eOne <<< argQ; eA ← eZ + eW; *eA ← eV; eW ← eW + eOne; eK ← argN; eV ← eZ ]

open Reg in
/-- `pEvaluateAux` for the auxiliary variable `Reg.argQ` and the unit assignment of `Reg.argC`
(none when it is `N`), into `Reg.result` (`exec_evalAuxCode`). -/
def evalAuxCode : Code .standard 32 :=
  .seq auxStart (.seq (.loop (.lt eK eLim) auxBody) (.seq auxLast
    (.seq (elimCode.rename calleeBank) (ram[ eV ← #1; result ← eV - eLim ]))))

private theorem filterMap_range_succ (f : ℕ → Option ℕ) (j : ℕ) :
    (List.range (j + 1)).filterMap f = (List.range j).filterMap f ++ (f j).toList := by
  rw [List.range_succ (n := j), List.filterMap_append]
  cases h : f j <;> simp [h]

private theorem exec_auxBody {w N E y Q Z K k : ℕ} {P : PackedState} (z : Data 32)
    (hK : z.regs eK = K) (hk : z.regs eW = k) (hQ : z.regs eQ = Q) (hZ : z.regs eZ = Z)
    (hone : z.regs eOne = 1) (hmask : z.regs eMask = 2 ^ (N + 1) - 1)
    (htwo : z.regs eTwoN = 2 ^ N) (hN1 : z.regs eN1 = N + 1) (hpar : z.regs ePar = P.params)
    (hE : z.regs Reg.numE = E) (hy : z.regs Reg.argC = y) (hKN : K < E + N)
    (hv : K < E → z.mem (Q + K) = P.eqnRows.getD K 0)
    (hfv : K < E → Fits w (P.eqnRows.getD K 0)) (hfpar : Fits w P.params)
    (hw : N + 2 ≤ w) (hfQ : Fits w (Q + E)) (hfZ : Fits w (Z + k + 1)) (hfK : Fits w (K + 1)) :
    ∃ z', ExecWithin w auxBody z z' 16 ∧ z'.regs eK = K + 1 ∧
      z'.regs eW = k + (auxRow N E y P K).toList.length ∧
      z'.mem = (match auxRow N E y P K with
        | some v => Function.update z.mem (Z + k) v
        | none => z.mem) := by
  have hNw : Fits w (2 ^ (N + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine WP.exists_execWithin ?_
  unfold auxBody
  by_cases hKE : K < E
  case' pos =>
    have hv' := hv hKE
    have hfv' := hfv hKE
    have hbit : (P.eqnRows.getD K 0 >>> (N + 1)) &&& 1 =
        ((P.eqnRows.getD K 0).testBit (N + 1)).toNat := Nat.shiftRight_and_one _ _
    have hmod : P.eqnRows.getD K 0 &&& 2 ^ (N + 1) - 1 = P.eqnRows.getD K 0 % 2 ^ (N + 1) :=
      Nat.and_two_pow_sub_one_eq_mod _ _
    have hfm := Nat.mod_lt (P.eqnRows.getD K 0) (Nat.two_pow_pos (N + 1))
    cases ha : (P.eqnRows.getD K 0).testBit (N + 1)
    case' false =>
      have hr : auxRow N E y P K = none := by
        simp only [auxRow, eqnAuxRow, hKE, ha, ↓reduceIte, Bool.false_eq_true]
      wram_exec * [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hv', hbit, ha,
        Bool.toNat_false]
    case' true =>
      have hr : auxRow N E y P K = some (P.eqnRows.getD K 0 % 2 ^ (N + 1)) := by
        simp only [auxRow, eqnAuxRow, hKE, ha, ↓reduceIte]
      wram_exec * [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hv', hbit, ha,
        hmod, Bool.toNat_true]
  case' neg =>
    have hpN : K - E < N := by omega
    have hbit : (P.params >>> (K - E)) &&& 1 = (P.params.testBit (K - E)).toNat :=
      Nat.shiftRight_and_one _ _
    have hsh : 1 <<< (K - E) = 2 ^ (K - E) := Nat.one_shiftLeft _
    have hp2 : 2 ^ (K - E) < 2 ^ N := Nat.pow_lt_pow_right (by decide) hpN
    have hN1lt : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hor : 2 ^ (K - E) ||| 2 ^ N < 2 ^ (N + 1) :=
      Nat.or_lt_two_pow (hp2.trans hN1lt) hN1lt
    cases ha : P.params.testBit (K - E)
    case' false =>
      have hr : auxRow N E y P K = none := by
        simp only [auxRow, paramAuxRow, hKE, ha, ↓reduceIte, Bool.false_eq_true]
      wram_exec * [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hbit, ha,
        Bool.toNat_false]
    case' true =>
      by_cases hyp : K - E = y
      case' pos =>
        subst hyp
        have hr : auxRow N E (K - E) P K = some (2 ^ (K - E) ||| 2 ^ N) := by
          simp only [auxRow, paramAuxRow, hKE, ha, ↓reduceIte, unitWord, beq_self_eq_true]
        wram_exec * [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hbit, ha, hsh,
          Bool.toNat_true]
      case' neg =>
        have hr : auxRow N E y P K = some (2 ^ (K - E)) := by
          simp only [auxRow, paramAuxRow, hKE, ha, ↓reduceIte, unitWord,
            beq_eq_false_iff_ne.2 hyp, Bool.false_eq_true, Nat.or_zero]
        wram_exec * [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hbit, ha, hsh,
          hyp, Bool.toNat_true]
  all_goals exact ⟨by wram_simp, by wram_simp; simp [hr], by wram_simp [hr]⟩

private theorem evalAuxCode_preserves {i : Fin 32} (hi : 14 ≤ i.val) : evalAuxCode.Preserves i := by
  have hbank := Code.preservesAll_rename_of_false
    (keep := fun j : Fin 32 => decide (14 ≤ j.val)) (f := calleeBank)
    (fun j => by simp [calleeBank_val]) elimCode
  exact Code.preserves_of_preservesAllPred (P := fun j : Fin 32 => 14 ≤ j.val)
    (by simp only [evalAuxCode, Code.preservesAll, hbank]; decide) i hi

/-- The time bound of `evalAuxCode` in the library's Word-RAM cost model. -/
@[expose] def evalAuxTime (N E : ℕ) : ℕ := 18 * (E + N) + 30 * (E + N + 2) * (N + 1) + 34

/-- **The evaluation oracle on the memory image.** With the base address `b`, the name bound `N`,
the numbers `E` and `n` of equation words and parameter rows, a name `y` and an auxiliary name
`a < N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn`, `Reg.argC` and `Reg.argQ`, for the image
of `P` at `b` with a word-sized parameter mask and `E` word-sized equation words, `evalAuxCode`
leaves `(pEvaluateAux N E a P (· == y)).toNat` in `Reg.result` within `evalAuxTime N E`
instructions, at every width `w ≥ N + 2` at which the end `Z + E + N + 1` of the scratch window at
`Z = top` (`Layout.top`, the first address past the image) fits. It keeps every register from `14`
on and every memory cell outside `[Z, Z + E + N + 1)`. -/
theorem exec_evalAuxCode {w b N E n y a : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hy : x.regs Reg.argC = y) (ha : x.regs Reg.argQ = a)
    (haN : a < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hel : P.eqnRows.length = E) (hpar : Fits w P.params)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z, ExecWithin w evalAuxCode x z (evalAuxTime N E) ∧
      z.regs Reg.result = (pEvaluateAux N E a P (fun j => j == y)).toNat ∧
      (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) ∧
      ∀ c, (c < Layout.top ⟨b, N, E, n⟩ ∨ Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ c) →
        z.mem c = x.mem c := by
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr ⊢
  set Q := b + 5 + 3 * N with hQdef
  set Z := b + 5 + 3 * N + E + n + 2 * N with hZdef
  set L : ℕ → List ℕ := fun j => (List.range j).filterMap (auxRow N E y P) with hL
  have hNw : Fits w (2 ^ (N + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hN1lt : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hLle : ∀ j, (L j).length ≤ j := fun j =>
    (List.length_filterMap_le _ _).trans (List.length_range).le
  have hs₁ : 1 <<< N = 2 ^ N := Nat.one_shiftLeft _
  have hs₂ : 1 <<< (N + 1) = 2 ^ (N + 1) := Nat.one_shiftLeft _
  have hu : 1 <<< a = unitWord N a false := by simp [unitWord, Nat.one_shiftLeft]
  have hu_lt : unitWord N a false < 2 ^ N := by
    simp only [unitWord, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
    exact Nat.pow_lt_pow_right (by decide) haN
  obtain ⟨z, hz, hres, hfr⟩ : ∃ z, ExecWithin w evalAuxCode x z (evalAuxTime N E) ∧
      z.regs Reg.result = (pEvaluateAux N E a P (fun j => j == y)).toNat ∧
      ∀ c, (c < Z ∨ Z + E + N + 1 ≤ c) → z.mem c = x.mem c := by
    refine WP.exists_execWithin ?_
    wram_exec * [evalAuxCode, auxStart, hb, hN, hE, hn, hI.params, hs₁, hs₂]
    refine WP.loop_count (N := E + N) (T := 16)
      (fun j z => z.regs eW = (L j).length ∧ Block.HoldsList Z (L j) z.mem ∧
        ∀ c, (c < Z ∨ Z + j ≤ c) → z.mem c = x.mem c)
      (by decide) (by wram_simp) (by wram_simp [Nat.zero_le])
      ⟨by wram_simp; rfl, by wram_simp; exact Block.holdsList_nil _ _, fun _ _ => rfl⟩ ?_ ?_
    · intro K hlt _ mem hK ⟨hk, hrec, hfr⟩
      wram_simp at hK hk hrec hfr
      have hkK := hLle K
      have hhv : K < E → mem (Q + K) = P.eqnRows.getD K 0 := fun hKE => by
        rw [hfr _ (.inl (by omega))]; exact hI.eqnRow (e := K) (by omega)
      wram_call (exec_auxBody (N := N) (E := E) (y := y) (Q := Q) (Z := Z) (K := K)
          (k := (L K).length) (P := P))
          [hK, hk, show b + (N + N + N) + 5 = Q by omega,
            show b + (N + N + N) + 5 + E + n + N + N = Z by omega, hhv, heq K]
        with z' ⟨hK', hk', hm'⟩
      wram_simp at hm'
      have hLs : L (K + 1) = L K ++ (auxRow N E y P K).toList := filterMap_range_succ _ K
      refine ⟨le_rfl, hK', by rw [hk', hLs, List.length_append], ?_⟩
      rw [hLs, hm']
      cases auxRow N E y P K with
      | none => exact ⟨by simpa using hrec, fun c hc => hfr c (by omega)⟩
      | some v =>
        exact ⟨hrec.append_one v, fun c hc => by dsimp only; update_simp; exact hfr c (by omega)⟩
    · intro v₁ m₁ hK₁ ⟨k₁, rec₁, fr₁⟩
      wram_simp at hK₁ k₁ rec₁ fr₁
      set W := L (E + N) ++ [unitWord N a false] with hW
      have hWlen : W.length = (L (E + N)).length + 1 := by simp [hW]
      have hkle := hLle (E + N)
      wram_exec * [auxLast, k₁, ha, hN, hu,
        show b + (N + N + N) + 5 + E + n + N + N = Z by omega]
      have hrows₂ : Block.HoldsList Z W (Function.update m₁ (Z + (L (E + N)).length)
          (unitWord N a false)) := rec₁.append_one _
      have hWlt : ∀ v ∈ W, v < 2 ^ (N + 1) := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨K, hK, hKv⟩ := List.mem_filterMap.1 hv
          have hK' := List.mem_range.1 hK
          unfold auxRow eqnAuxRow paramAuxRow at hKv
          split_ifs at hKv with h₁ h₂ h₃ <;> cases hKv
          · exact Nat.mod_lt _ (by simp)
          · rw [unitWord_eq (by omega : K - E < N)]; exact rowWord_toDenseRow_lt _ _ _
        · rw [List.mem_singleton.1 hv, unitWord_eq haN]
          exact rowWord_toDenseRow_lt _ _ _
      have hcb : ∀ j : Fin 14, calleeBank j = ⟨j.val, by omega⟩ :=
        fun j => Fin.ext (calleeBank_val j)
      have helim (z₀ : Data 32) (hzK : z₀.regs eK = N) (hzW : z₀.regs eW = W.length)
          (hzV : z₀.regs eV = Z)
          (hzm : z₀.mem = Function.update m₁ (Z + (L (E + N)).length) (unitWord N a false)) :
          ∃ y₃, ExecWithin w (elimCode.rename calleeBank) z₀ y₃
            (30 * (W.length + 1) * (N + 1)) ∧
            y₃.regs eLim = ((cols W N).all fun v => !v.testBit N).toNat ∧
            ∀ c, (c < Z ∨ Z + W.length ≤ c) →
              y₃.mem c = Function.update m₁ (Z + (L (E + N)).length) (unitWord N a false) c := by
        obtain ⟨u, hu', hu12, -, hum⟩ := exec_elimCode_words (w := w) (n := N) (b := Z) W
          (Data.comap calleeBank z₀) (by rw [Data.comap_regs, hcb]; exact hzK)
          (by rw [Data.comap_regs, hcb]; exact hzW) (by rw [Data.comap_regs, hcb]; exact hzV)
          (fun j hj => by simpa [hzm, List.getD_eq_getElem?_getD, hj] using hrows₂.get j hj) hWlt
          (by omega) (by rw [hWlen]; fits)
        obtain ⟨y₃, e₃, ⟨h12, hm₃⟩, -⟩ := ExecWithin.rename_post calleeBank_injective
          (Q := fun z => z.regs 12 = ((cols W N).all fun v => !v.testBit N).toNat ∧
            ∀ c, (c < Z ∨ Z + W.length ≤ c) → z.mem c =
              Function.update m₁ (Z + (L (E + N)).length) (unitWord N a false) c)
          ⟨u, hu', hu12, fun c hc => by simpa [hzm] using hum c hc⟩
        exact ⟨y₃, e₃, by rw [Data.comap_regs, hcb] at h12; exact h12, hm₃⟩
      wram_call helim [hWlen] with y₃ ⟨hL₃, hm₃'⟩
      have hval : 1 - ((cols W N).all fun v => !v.testBit N).toNat =
          (pEvaluateAux N E a P (fun j => j == y)).toNat := by
        rw [pEvaluateAux, auxWords_eq_filterMap]
        cases ((cols W N).all fun v => !v.testBit N) <;> rfl
      have hle := Bool.toNat_le ((cols W N).all fun v => !v.testBit N)
      wram_exec * [hL₃]
      have : 30 * (W.length + 1) * (N + 1) ≤ 30 * (E + N + 2) * (N + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      refine ⟨by wram_simp [evalAuxTime]; omega, by wram_simp [hval], fun c hc => ?_⟩
      wram_simp
      rw [hm₃' c (by rw [hWlen]; omega)]
      update_simp
      exact fr₁ c (by omega)
  exact ⟨z, hz, hres, fun i hi => hz.regs_eq (evalAuxCode_preserves hi), hfr⟩

/-! ### The affine representation

`pFindAffineRep N E a P` is the constant `c = pEvaluateAux N E a P (fun _ => false)` and the sum
of `2 ^ y` over the parameters `y < N` whose unit assignment changes the value. The code queries
the oracle once for `y = N` (the constant, by `pEvaluateAux_eq_N`) and once for every `y < N`, with
the loop index in `Reg.argC` (where the oracle reads its assignment), the constant in `Reg.tmp₁`
and the partial sum in `Reg.tmp₂`. -/

private theorem sum_filter_range_succ (q : ℕ → Bool) (j : ℕ) :
    (((List.range (j + 1)).filter q).map (2 ^ ·)).sum =
      (((List.range j).filter q).map (2 ^ ·)).sum + if q j then 2 ^ j else 0 := by
  rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
  cases h : q j <;> simp [h]

open Reg in
/-- The constant query: the unit assignment of `N`. -/
private def farStart : Code .standard 32 := ram[ argC ← argN ]

open Reg in
/-- The constant into `Reg.tmp₁`, the empty sum into `Reg.tmp₂`, the first parameter. -/
private def farInit : Code .standard 32 := ram[ tmp₁ ← result; tmp₂ ← #0; argC ← #0 ]

/-- The parameter bit. -/
private abbrev aP : Fin 32 := 1
/-- The added word. -/
private abbrev aD : Fin 32 := 2
/-- Constant one. -/
private abbrev aOne : Fin 32 := 3

open Reg in
/-- Add `2 ^ y` to `Reg.tmp₂` when the parameter bit `y = Reg.argC` is set and the value of the
oracle in `Reg.result` differs from the constant in `Reg.tmp₁`; then the next parameter. -/
private def farTail : Code .standard 32 := ram[
  aOne ← #1; aP ← *base; aP ← aP >>> argC; aP ← aP &&& aOne; aD ← result ^^^ tmp₁;
  aD ← aP &&& aD; aD ← aD <<< argC; tmp₂ ← tmp₂ + aD; argC ← argC + aOne ]

open Reg in
/-- `pFindAffineRep` for the auxiliary variable `Reg.argQ`: the constant into `Reg.tmp₁`, the mask
into `Reg.tmp₂` (`exec_findAffineRepCode`). -/
def findAffineRepCode : Code .standard 32 :=
  .seq farStart (.seq evalAuxCode (.seq farInit
    (.loop (.lt argC argN) (.seq evalAuxCode farTail))))

private theorem exec_farTail {w b N y S pm : ℕ} {pb ev cb : Bool} (z : Data 32)
    (hy : z.regs Reg.argC = y) (hres : z.regs Reg.result = ev.toNat)
    (hc : z.regs Reg.tmp₁ = cb.toNat) (hS : z.regs Reg.tmp₂ = S) (hb : z.regs Reg.base = b)
    (hpm : z.mem b = pm) (hpb : pm.testBit y = pb) (hpar : Fits w pm) (hw : N + 2 ≤ w)
    (hfit : Fits w (S + 2 ^ y)) (hfy : Fits w (y + 1)) :
    ∃ z', ExecWithin w farTail z z' 9 ∧ z'.mem = z.mem ∧ z'.regs Reg.argC = y + 1 ∧
      z'.regs Reg.tmp₂ = S + (if (pb && (ev != cb)) then 2 ^ y else 0) := by
  have hNw : Fits w (2 ^ N) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hbit : pm >>> y &&& 1 = pb.toNat := by rw [Nat.shiftRight_and_one, hpb]
  have hsh : 1 <<< y = 2 ^ y := Nat.one_shiftLeft _
  have l₀ : 0 <<< y = 0 := by simp
  have l₁ : (1 : ℕ) ^^^ 1 = 0 := by decide
  have l₂ : (1 : ℕ) ^^^ 0 = 1 := by decide
  have l₃ : (0 : ℕ) ^^^ 1 = 1 := by decide
  have l₄ : (0 : ℕ) ^^^ 0 = 0 := by decide
  have l₅ : (1 : ℕ) &&& 1 = 1 := by decide
  have l₆ : (1 : ℕ) &&& 0 = 0 := by decide
  have l₇ : (0 : ℕ) &&& 1 = 0 := by decide
  have l₈ : (0 : ℕ) &&& 0 = 0 := by decide
  refine WP.exists_execWithin ?_
  unfold farTail
  cases pb <;> cases ev <;> cases cb
  all_goals
    wram_exec * [hy, hres, hc, hS, hb, hpm, hbit, hsh, l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈,
      Nat.add_zero, Bool.toNat_true, Bool.toNat_false]
    exact ⟨rfl, by wram_simp, by wram_simp; simp⟩

/-- The time bound of `findAffineRepCode` in the library's Word-RAM cost model: `N + 1` oracle
queries and `11 N + 6` further instructions. -/
@[expose] def findAffineRepTime (N E : ℕ) : ℕ := (N + 1) * evalAuxTime N E + 11 * N + 6

/-- **The affine representation on the memory image.** With the base address `b`, the name bound
`N`, the numbers `E` and `n` of equation words and parameter rows and an auxiliary name `a < N` in
`Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.argQ`, for the image of `P` at `b` with at
most `N` gate rows, at most `n` parameter rows, at most `N` pair records, a word-sized parameter
mask and `E` word-sized equation words, `findAffineRepCode` leaves the constant
`(pFindAffineRep N E a P).1` (as `0` or `1`) in `Reg.tmp₁` and the mask `(pFindAffineRep N E a P).2`
in `Reg.tmp₂` within `findAffineRepTime N E` instructions, at every width `w ≥ N + 2` at which the
end `Z + E + N + 1` of the scratch window at `Z = top` (`Layout.top`, the first address past the
image) fits. It leaves `N` in `Reg.argC`, keeps every other register from `14` on and every memory
cell outside `[Z, Z + E + N + 1)`, so the image of `P` too. -/
theorem exec_findAffineRepCode {w b N E n a : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (ha : x.regs Reg.argQ = a) (haN : a < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hgl : P.gateRows.length ≤ N)
    (hel : P.eqnRows.length = E) (hpl : P.phiRows.length ≤ n) (hk : P.pairs.length ≤ N)
    (hpar : Fits w P.params) (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z, ExecWithin w findAffineRepCode x z (findAffineRepTime N E) ∧
      z.regs Reg.tmp₁ = (pFindAffineRep N E a P).1.toNat ∧
      z.regs Reg.tmp₂ = (pFindAffineRep N E a P).2 ∧ z.regs Reg.argC = N ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        z.regs i = x.regs i) ∧
      Stored ⟨b, N, E, n⟩ P z.mem ∧
      ∀ c, (c < Layout.top ⟨b, N, E, n⟩ ∨ Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ c) →
        z.mem c = x.mem c := by
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr ⊢
  set cst := pEvaluateAux N E a P (fun _ => false)
  set q : ℕ → Bool := fun y =>
    P.params.testBit y && (pEvaluateAux N E a P (fun j => j == y) != cst)
  set M : ℕ → ℕ := fun j => (((List.range j).filter q).map (2 ^ ·)).sum
  have hNw : Fits w (2 ^ N) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hbody_pres : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₂ →
      (Code.seq evalAuxCode farTail).Preserves i := fun i hi hC h2 =>
    ⟨evalAuxCode_preserves hi, Code.preserves_of_preservesAllPred
      (P := fun r : Fin 32 => 14 ≤ r.val ∧ r ≠ Reg.argC ∧ r ≠ Reg.tmp₂) (by decide) i ⟨hi, hC, h2⟩⟩
  refine WP.exists_execWithin ?_
  wram_exec * [findAffineRepCode, farStart, hN]
  wram_call (exec_evalAuxCode (b := b) (N := N) (E := E) (n := n) (y := N) (a := a) (P := P))
      [htop ▸ haddr, hI, hel, hpar, heq]
    with x₂ ⟨s₂, r₂, m₂⟩
  rw [htop] at m₂
  have hs : x₂.regs Reg.result = cst.toNat := by rw [s₂, pEvaluateAux_eq_N]
  have hcst := Bool.toNat_le cst
  wram_exec * [farInit, hs]
  refine WP.loop_count (N := N) (T := evalAuxTime N E + 9)
    (fun j z => z.regs Reg.tmp₂ = M j ∧
      ∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
        b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → z.mem c = x.mem c)
    (hbody_pres _ (by decide) (by decide) (by decide))
    (by wram_simp [r₂ Reg.argN (by decide), hN]) (by wram_simp [Nat.zero_le])
    ⟨by wram_simp; rfl, fun c hc => by wram_simp [m₂ c hc]⟩ ?_ ?_
  · intro j hlt v mem hj ⟨hS, hm⟩
    wram_simp at hj hS hm
    have hIz : Stored ⟨b, N, E, n⟩ P mem :=
      hI.of_eq_below hgl hel.le hpl hk
        fun c hc => hm c (.inl (by dsimp only [Layout.top] at hc; omega))
    set z₀ := Data.havoc (evalAuxCode.seq farTail)
      (((x₂.set Reg.tmp₁ cst.toNat).set Reg.tmp₂ 0).set Reg.argC 0) v mem
    have hreg : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        z₀.regs i = x.regs i := fun i hi hC h1 h2 => by
      rw [Data.havoc_regs_of_preserves (hbody_pres i hi hC h2)]
      wram_simp [r₂ i hi]
    have heval := exec_evalAuxCode (b := b) (N := N) (E := E) (n := n) (y := j) (a := a)
      (P := P) z₀
      ((hreg _ (by decide) (by decide) (by decide) (by decide)).trans hb)
      ((hreg _ (by decide) (by decide) (by decide) (by decide)).trans hN)
      ((hreg _ (by decide) (by decide) (by decide) (by decide)).trans hE)
      ((hreg _ (by decide) (by decide) (by decide) (by decide)).trans hn)
      hj ((hreg _ (by decide) (by decide) (by decide) (by decide)).trans ha)
      haN hw (htop ▸ haddr) (by rwa [Data.havoc_mem]) hel hpar heq
    wram_call heval with z₁ ⟨s₁, k₁, n₁⟩
    rw [htop] at n₁
    wram_simp [z₀] at n₁
    have hc₁ : z₁.regs Reg.tmp₁ = cst.toNat := by
      rw [k₁ _ (by decide),
        Data.havoc_regs_of_preserves (hbody_pres _ (by decide) (by decide) (by decide))]
      wram_simp
    have hMj : M j < 2 ^ j := sum_map_two_pow_filter_range_lt j q
    have h2 : 2 ^ (j + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hlt
    rw [Nat.pow_succ] at h2
    have htail := exec_farTail (b := b) (N := N) (y := j) (S := M j) (pm := P.params)
      (pb := P.params.testBit j) (ev := pEvaluateAux N E a P (fun k => k == j)) (cb := cst) z₁
      ((k₁ _ (by decide)).trans hj) s₁ hc₁ ((k₁ _ (by decide)).trans hS)
      ((k₁ _ (by decide)).trans ((hreg _ (by decide) (by decide) (by decide) (by decide)).trans hb))
      (by rw [n₁ b (.inl (by omega)), hm b (.inl (by omega))]; exact hI.params)
      rfl hpar hw (by fits) (by fits)
    wram_call htail with z₂ ⟨m₂', c₂, S₂⟩
    exact ⟨by omega, c₂, S₂.trans (sum_filter_range_succ q j).symm,
      fun c hc => by rw [m₂', n₁ c hc, hm c hc]⟩
  · intro _ _ hC ⟨S₄, m₄⟩
    have htime : N * (evalAuxTime N E + 9 + 2) = N * evalAuxTime N E + 11 * N := by ring
    have htime' : (N + 1) * evalAuxTime N E = N * evalAuxTime N E + evalAuxTime N E := by ring
    refine ⟨by wram_simp [findAffineRepTime]; omega, ?_, S₄, hC, fun i hi h₁ h₂ h₃ => ?_,
      hI.of_eq_below hgl hel.le hpl hk
        fun c hc => m₄ c (.inl (by dsimp only [Layout.top] at hc; omega)), m₄⟩
    · rw [Data.havoc_regs_of_preserves (hbody_pres _ (by decide) (by decide) (by decide))]
      wram_simp
      rfl
    · rw [Data.havoc_regs_of_preserves (hbody_pres i hi h₁ h₃)]
      wram_simp [r₂ i hi]

end Cslib.Algorithms.WordRAM.Refuter4n
