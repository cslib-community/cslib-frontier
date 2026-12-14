/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.DualRail
import Mathlib.Data.List.GetD

/-!
# A WDDL check for large netlists

`Cslib.Digital.DualRailNetlist.isWDDL` looks pairs up in the list of pairs and gates up by
index, so its cost grows with the square of the netlist; for a netlist with thousands of lookup
tables the kernel cannot evaluate it. This module gives a check that the kernel can evaluate on
such netlists, and proves it sound.

**The canonical numbering.** The check fixes the rail pairs instead of reading them: pair `k` is
`(2 k, 2 k + 1)` (`Cslib.Digital.canonicalPairs`, `Cslib.Digital.Netlist.canonicalDualRail`), so
the true rail of every pair is an even signal and its false rail the next one. The inputs, the
flip-flops and the gates then come in pairs, with an even number of inputs; an untrusted
generator renumbers a netlist into this form (it orders the inputs, the flip-flops and the
topologically sorted gates by pairs, true rail first). Whether two wires are the rails of one
pair, and which pair a wire is on, are then arithmetic (`Cslib.Digital.canonicalRailPair`,
`Cslib.Digital.canonicalPairOf`).

**The check** (`Cslib.Digital.Netlist.wddlCheck`): the netlist is well formed and positive, it
has an even number of inputs, the flip-flop inputs `D` come in pairs that are the rails of a pair
(differential registers), and the gates come in pairs that are compound gates
(`Cslib.Digital.compoundOK`) or lookup-table pairs (`Cslib.Digital.lutPairOK`). Every part is one
pass over a list, and each pair of gates costs at most the enumeration of the values of the at
most eight pairs its tables read.

**Soundness** (`Cslib.Digital.Netlist.isWDDL_of_wddlCheck`): if the check accepts, the netlist
with its canonical pairs is a WDDL netlist, so the switching theorem
(`Cslib.Digital.DualRailNetlist.mem_risingWires_pair`) and the declared current model
(`Cslib.Digital.DualRailNetlist.toDeclared`) apply to it.

## Main definitions

* `Cslib.Digital.canonicalPairs`, `Cslib.Digital.Netlist.canonicalDualRail`,
  `Cslib.Digital.canonicalRailPair`, `Cslib.Digital.canonicalPairOf`, `Cslib.Digital.allPairs`.
* `Cslib.Digital.gateOK`, `Cslib.Digital.gatesCheck`: the checks of one gate and of the gates in
  pairs.
* `Cslib.Digital.Netlist.wddlCheck`.

## Main results

* `Cslib.Digital.gatesCheck_append`: the check of the gates in pieces, put together.
* `Cslib.Digital.Netlist.isWDDL_of_wddlCheck`.
-/

@[expose] public section

namespace Cslib.Digital

/-- The canonical rail pairs: pair `k` is `(2 k, 2 k + 1)`, for `k < n`. -/
def canonicalPairs (n : ℕ) : List RailPair := (List.range n).map fun k => ⟨2 * k, 2 * k + 1⟩

/-- Whether `a` and `b` are the two rails of one of the first `n` canonical pairs, in either
order. -/
def canonicalRailPair (n a b : ℕ) : Bool :=
  (a % 2 == 0 && b == a + 1 || b % 2 == 0 && a == b + 1) && decide (max a b < 2 * n)

/-- The canonical pair of rail `a`, among the first `n`. -/
def canonicalPairOf (n a : ℕ) : Option RailPair :=
  if a / 2 < n then some ⟨2 * (a / 2), 2 * (a / 2) + 1⟩ else none

/-- Whether a list splits into consecutive pairs `(l[2 i], l[2 i + 1])` that all pass the test
`f`. -/
def allPairs {α : Type*} (f : α → α → Bool) : List α → Bool
  | a :: b :: l => f a b && allPairs f l
  | [] => true
  | [_] => false

/-- The checks of one gate whose output is signal `w`: as many operands as its arity, all below
`w`, and positive. -/
def gateOK (w : ℕ) (g : Op × List ℕ) : Bool :=
  decide (g.2.length = signature.Arity g.1) && g.2.all (· < w) && g.1.isPositive

/-- **The checks of the gates**, from the gate pair `k` on, among `n` canonical pairs, with `s`
inputs and flip-flops: each gate passes `Cslib.Digital.gateOK`, and each pair of consecutive gates
is a compound gate or a lookup-table pair. A list of gates can be checked in pieces
(`Cslib.Digital.gatesCheck_append`). -/
def gatesCheck (n s : ℕ) : ℕ → List (Op × List ℕ) → Bool
  | k, g :: g' :: l => gateOK (s + 2 * k) g && gateOK (s + 2 * k + 1) g' &&
      (compoundOK (canonicalRailPair n) g g' ||
        lutPairOK (canonicalPairOf n) (s + 2 * k + 1) g g') &&
      gatesCheck n s (k + 1) l
  | _, [] => true
  | _, [_] => false

/-- The netlist `N` with the canonical pairs of its signals. -/
def Netlist.canonicalDualRail (N : Netlist) : DualRailNetlist :=
  ⟨N, canonicalPairs (N.signalCount / 2)⟩

/-- **The WDDL check for large netlists**, with the canonical pairs: see the module
documentation. -/
def Netlist.wddlCheck (N : Netlist) : Bool :=
  N.inputs % 2 == 0 && N.next.all (· < N.signalCount) &&
    allPairs (canonicalRailPair (N.signalCount / 2)) N.next &&
    gatesCheck (N.signalCount / 2) (N.inputs + N.regs) 0 N.gates

/-- **Checking the gates in pieces**: two consecutive pieces of gates, the second starting at the
gate pair where the first ends, pass `gatesCheck` together if they pass it apart. -/
theorem gatesCheck_append {n s : ℕ} : ∀ {k k' : ℕ} {l₁ l₂ : List (Op × List ℕ)},
    gatesCheck n s k l₁ = true → gatesCheck n s k' l₂ = true → 2 * k' = 2 * k + l₁.length →
      gatesCheck n s k (l₁ ++ l₂) = true
  | _, _, [], _, _, h₂, hk => by simp only [List.length_nil] at hk; rwa [List.nil_append,
      show _ = _ from Nat.eq_of_mul_eq_mul_left (by norm_num) hk.symm]
  | _, _, [_], _, h₁, _, _ => by simp [gatesCheck] at h₁
  | k, k', g :: g' :: l, l₂, h₁, h₂, hk => by
    simp only [gatesCheck, Bool.and_eq_true, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, gatesCheck_append h₁.2 h₂ (by simp only [List.length_cons] at hk; omega)⟩

variable {α : Type*} {f : α → α → Bool}

private theorem allPairs_spec : ∀ (l : List α), allPairs f l = true →
    l.length % 2 = 0 ∧ ∀ i (hi : 2 * i + 1 < l.length), f l[2 * i] l[2 * i + 1] = true
  | [], _ => ⟨rfl, fun _ hi => absurd hi (by simp)⟩
  | [_], h => by simp [allPairs] at h
  | a :: b :: l, h => by
    simp only [allPairs, Bool.and_eq_true] at h
    obtain ⟨hl, hf⟩ := allPairs_spec l h.2
    refine ⟨by simp only [List.length_cons]; omega, fun i hi => ?_⟩
    rcases i with _ | i
    · simpa using h.1
    · simpa [show 2 * (i + 1) = 2 * i + 2 by ring] using
        hf i (by simp only [List.length_cons] at hi; omega)

private theorem gatesCheck_spec {n s : ℕ} : ∀ (k : ℕ) (l : List (Op × List ℕ)),
    gatesCheck n s k l = true → l.length % 2 = 0 ∧ ∀ i (hi : 2 * i + 1 < l.length),
      gateOK (s + 2 * (k + i)) l[2 * i] = true ∧ gateOK (s + 2 * (k + i) + 1) l[2 * i + 1] = true ∧
      (compoundOK (canonicalRailPair n) l[2 * i] l[2 * i + 1] ||
        lutPairOK (canonicalPairOf n) (s + 2 * (k + i) + 1) l[2 * i] l[2 * i + 1]) = true
  | _, [], _ => ⟨rfl, fun _ hi => absurd hi (by simp)⟩
  | _, [_], h => by simp [gatesCheck] at h
  | k, g :: g' :: l, h => by
    simp only [gatesCheck, Bool.and_eq_true] at h
    obtain ⟨hl, hf⟩ := gatesCheck_spec (k + 1) l h.2
    refine ⟨by simp only [List.length_cons]; omega, fun i hi => ?_⟩
    rcases i with _ | i
    · exact ⟨by simpa using h.1.1.1, by simpa using h.1.1.2, by simpa using h.1.2⟩
    · have := hf i (by simp only [List.length_cons] at hi; omega)
      rw [show k + 1 + i = k + (i + 1) by omega] at this
      simpa [show 2 * (i + 1) = 2 * i + 2 by ring] using this

private theorem rails_canonical (N : Netlist) (n : ℕ) :
    (⟨N, canonicalPairs n⟩ : DualRailNetlist).rails = List.range (2 * n) := by
  simp only [DualRailNetlist.rails, canonicalPairs]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ]
    simp

private theorem isRailPair_canonical (N : Netlist) (n a b : ℕ) :
    (⟨N, canonicalPairs n⟩ : DualRailNetlist).isRailPair a b = canonicalRailPair n a b := by
  rw [Bool.eq_iff_iff]
  simp only [DualRailNetlist.isRailPair, canonicalPairs, Bool.or_eq_true, List.contains_iff_mem,
    List.mem_map, List.mem_range, RailPair.mk.injEq, canonicalRailPair, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩) <;> omega
  · rintro ⟨h | h, hm⟩
    · exact .inl ⟨a / 2, by omega, by omega, by omega⟩
    · exact .inr ⟨b / 2, by omega, by omega, by omega⟩

private theorem pairOf_canonical (N : Netlist) (n a : ℕ) :
    (⟨N, canonicalPairs n⟩ : DualRailNetlist).pairOf a = canonicalPairOf n a := by
  simp only [DualRailNetlist.pairOf]
  induction n with
  | zero => simp [canonicalPairs, canonicalPairOf]
  | succ n ih =>
    rw [canonicalPairs, List.range_succ, List.map_append, List.find?_append, ← canonicalPairs, ih]
    simp only [canonicalPairOf, List.map_cons, List.map_nil]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · simp only [Option.none_or, List.find?_cons, List.find?_nil]
      rcases Bool.eq_false_or_eq_true (2 * n == a || 2 * n + 1 == a) with h3 | h3 <;>
        simp only [h3] <;> simp only [Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff,
          beq_eq_false_iff_ne, ne_eq] at h3
      · congr 2 <;> omega
      · omega
    · simp only [Option.none_or, List.find?_cons, List.find?_nil]
      rcases Bool.eq_false_or_eq_true (2 * n == a || 2 * n + 1 == a) with h3 | h3 <;>
        simp only [h3]
      simp only [Bool.or_eq_true, beq_iff_eq] at h3
      omega

/-- A netlist that passes the check is well formed and positive. -/
private theorem Netlist.wellFormed_isPositive_of_wddlCheck {N : Netlist} (h : N.wddlCheck = true) :
    N.WellFormed = true ∧ N.isPositive = true := by
  simp only [wddlCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, hnext⟩, -⟩, hgates⟩ := h
  obtain ⟨hgl, hg⟩ := gatesCheck_spec 0 N.gates hgates
  -- every gate passes `gateOK` at its own signal
  have hok (j : ℕ) (hj : j < N.gates.length) :
      gateOK (N.inputs + N.regs + j) N.gates[j] = true := by
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · simpa using (hg i (by omega)).1
    · simpa [Nat.add_assoc] using (hg i (by omega)).2.1
  have hwf : N.WellFormed = true := by
    simp only [WellFormed, Circuits.codeCheck, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun ⟨⟨op, args⟩, j⟩ hm => ?_, List.all_eq_true.1 hnext⟩
    obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
    have := hok j hj
    rw [hgj] at this
    simp only [gateOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    simpa using this.1
  have hpos : N.isPositive = true := by
    simp only [isPositive, List.all_eq_true]
    intro g hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have := hok j hj
    simp only [gateOK, Bool.and_eq_true] at this
    exact this.2
  exact ⟨hwf, hpos⟩

/-- **The WDDL check is sound**: if it accepts a netlist, the netlist with its canonical pairs is
a WDDL netlist. -/
theorem Netlist.isWDDL_of_wddlCheck {N : Netlist} (h : N.wddlCheck = true) :
    N.canonicalDualRail.isWDDL = true := by
  obtain ⟨hwf, hpos⟩ := Netlist.wellFormed_isPositive_of_wddlCheck h
  simp only [wddlCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hin, hnext⟩, hregs⟩, hgates⟩ := h
  obtain ⟨hrl, hr⟩ := allPairs_spec N.next hregs
  obtain ⟨hgl, hg⟩ := gatesCheck_spec 0 N.gates hgates
  have hs : N.signalCount = N.inputs + N.next.length + N.gates.length := rfl
  have hreg : N.regs = N.next.length := rfl
  have hrails := rails_canonical N (N.signalCount / 2)
  simp only [canonicalDualRail, DualRailNetlist.isWDDL, hwf, hpos, Bool.true_and,
    Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨by simp only [hrails, List.nodup_range, decide_true], fun w hw => ?_⟩,
    fun w hw => ?_⟩, fun p hp => ?_⟩
  · simp only [hrails, List.mem_range] at hw
    exact decide_eq_true (by omega)
  · simp only [hrails, List.contains_iff_mem, List.mem_range]
    rw [List.mem_range] at hw
    omega
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hk
  simp only [DualRailNetlist.isPairOK, isRailPair_canonical, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases h1 : 2 * k + 1 < N.inputs
  · exact .inl (.inl ⟨by omega, h1⟩)
  by_cases h2 : 2 * k + 1 < N.inputs + N.regs
  · refine .inl (.inr ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, h2⟩, ?_⟩)
    have hi : 2 * (k - N.inputs / 2) + 1 < N.next.length := by omega
    have := hr (k - N.inputs / 2) hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simpa [show 2 * k - N.inputs = 2 * (k - N.inputs / 2) by omega,
      show 2 * k + 1 - N.inputs = 2 * (k - N.inputs / 2) + 1 by omega] using this
  refine .inr ⟨⟨by omega, by omega⟩, ?_⟩
  have hi : 2 * (k - (N.inputs + N.regs) / 2) + 1 < N.gates.length := by omega
  have := (hg (k - (N.inputs + N.regs) / 2) hi).2.2
  have e1 : 2 * k - (N.inputs + N.regs) = 2 * (k - (N.inputs + N.regs) / 2) := by omega
  have e2 : 2 * k + 1 - (N.inputs + N.regs) = 2 * (k - (N.inputs + N.regs) / 2) + 1 := by omega
  have e3 : N.inputs + N.regs + 2 * (0 + (k - (N.inputs + N.regs) / 2)) + 1 =
      max (2 * k) (2 * k + 1) := by
    omega
  have hrp : (⟨N, canonicalPairs (N.signalCount / 2)⟩ : DualRailNetlist).isRailPair =
      canonicalRailPair (N.signalCount / 2) :=
    funext fun a => funext fun b => isRailPair_canonical N _ a b
  have hpo : (⟨N, canonicalPairs (N.signalCount / 2)⟩ : DualRailNetlist).pairOf =
      canonicalPairOf (N.signalCount / 2) := funext (pairOf_canonical N _)
  rw [e3] at this
  simp only [DualRailNetlist.isCompound, DualRailNetlist.isLutPair, e1, e2,
    List.getElem?_eq_getElem (by omega : 2 * (k - (N.inputs + N.regs) / 2) < N.gates.length),
    List.getElem?_eq_getElem hi, hrp, hpo]
  simpa [Bool.or_eq_true] using this

/-! Clients: a chain of dual-rail `XOR` cells on lookup tables, checked in three pieces, and a
compound gate accepted and rejected. -/

/-- Cell `k` of a chain: the two lookup tables that Yosys gives a dual-rail `XOR`, of the input `b`
(pair `1`) and the output of cell `k - 1` (pair `k + 2`), or of the input `a` (pair `0`) for
`k = 0`. -/
private def xorCell (k : ℕ) : List (Op × List ℕ) :=
  let t := if k = 0 then 0 else 2 * (k + 2)
  [(.lut4 0xEAC0#16, [3, 2, t + 1, t]), (.lut4 0xFCA8#16, [3, 2, t + 1, t])]

/-- The chain of `n ≥ 1` cells, with the last output in a differential register. -/
private def xorChain (n : ℕ) : Netlist :=
  ⟨4, [2 * (n + 2), 2 * (n + 2) + 1], (List.range n).flatMap xorCell⟩

/-- The chain of `30` cells is a WDDL netlist with its canonical pairs: its gates are checked in
three pieces of `10` cells, put together by `gatesCheck_append`. -/
private example : (xorChain 30).canonicalDualRail.isWDDL = true := by
  refine Netlist.isWDDL_of_wddlCheck ?_
  have hg : (xorChain 30).gates = ((List.range' 0 10).flatMap xorCell ++
      (List.range' 10 10).flatMap xorCell) ++ (List.range' 20 10).flatMap xorCell := by decide
  have h := gatesCheck_append (n := 33) (s := 6) (k := 0) (k' := 20)
    (gatesCheck_append (k' := 10) (l₁ := (List.range' 0 10).flatMap xorCell)
      (l₂ := (List.range' 10 10).flatMap xorCell) (by decide +kernel) (by decide +kernel)
      (by decide))
    (l₂ := (List.range' 20 10).flatMap xorCell) (by decide +kernel) (by decide)
  rw [← hg] at h
  simp only [Netlist.wddlCheck, Bool.and_eq_true]
  exact ⟨⟨⟨by decide, by decide⟩, by decide⟩, h⟩

/-- A compound `AND` gate in the canonical numbering: inputs `(a, a')` and `(b, b')` (signals `0`
to `3`), a differential register (`4`, `5`) holding the gate, and the gate `AND(a, b)`,
`OR(a', b')` (`6`, `7`). The check accepts it. -/
private example : (⟨4, [6, 7], [(.and, [0, 2]), (.or, [1, 3])]⟩ : Netlist).wddlCheck = true := by
  decide

/-- With `AND` on both rails the two gates are not a compound gate, and the check rejects them. -/
private example : (⟨4, [6, 7], [(.and, [0, 2]), (.and, [1, 3])]⟩ : Netlist).wddlCheck = false := by
  decide

end Cslib.Digital
