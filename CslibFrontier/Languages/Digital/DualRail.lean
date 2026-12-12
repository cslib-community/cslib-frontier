/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Dual-rail precharge logic: exactly one rising wire per pair

**Dual rail.** A Boolean signal `v` is carried on a pair of wires `(t, f)`, the true and the false
rail: `(1, 0)` and `(0, 1)` are the valid states, and `(0, 0)` is the precharge state. Inverting
a dual-rail signal swaps its rails and needs no gate. A *dual-rail netlist*
(`Cslib.Digital.DualRailNetlist`) is a netlist of `Cslib.Digital.Netlist` together with a list of
rail pairs (`Cslib.Digital.RailPair`) of its signals. It is a *WDDL netlist*
(`Cslib.Digital.DualRailNetlist.isWDDL`) when

* every signal of the netlist is on exactly one rail of one pair;
* every gate is an `AND` or an `OR` (the netlist is positive);
* every pair is a pair of inputs, a pair of flip-flop outputs whose inputs `D` are again the rails
  of one pair (a differential register), or a *compound gate*: the true rail is `AND(a, b)` and
  the false rail `OR(a', b')`, or the true rail `OR(a, b)` and the false rail `AND(a', b')`,
  where `a, a'` are the two rails of one pair in either order, and so are `b, b'`; the operands
  of the second gate may be written in either order, `(a', b')` or `(b', a')`.

This is wave dynamic differential logic (WDDL) of Tiri and Verbauwhede [TiriVerbauwhede2004]: a
compound gate computes its true rail with a positive gate and its false rail with the De Morgan
dual gate. The compound gates here have two inputs; the compound `AND` and `OR` gates of any
number of inputs in the source correspond to trees of them.

**The cycle.** A clock cycle has two phases, both read off the step-map semantics. In the
*precharge* phase the inputs and the flip-flop outputs are `0` (`Cslib.Digital.Netlist.precharge`),
so every wire of a positive netlist is `0` (`Cslib.Digital.Netlist.getD_precharge`). In the
*evaluation* phase the inputs and the flip-flop outputs take valid dual-rail values `u` and `x`,
and the wires take the values `N.signals u x`. No wire rises from the evaluation phase back to the
precharge phase (`Cslib.Digital.Netlist.risingWires_precharge`), so the `0 → 1` transitions of
a cycle are those from `N.precharge` to `N.signals u x`. The flip-flops take their next state
`N.step u x` at the end of the evaluation phase; in a WDDL netlist it is again a valid dual-rail
state (`Cslib.Digital.DualRailNetlist.stateValid_step`), so the registers of a WDDL netlist switch
once per cycle between valid states.

**The switching theorem.** In a WDDL netlist with valid dual-rail inputs and state, every pair
ends the evaluation phase in a valid state
(`Cslib.Digital.DualRailNetlist.valid_signals`, by induction on the gates), and exactly one wire of
each pair rises, whatever the data: the true rail if the pair's value is `1`, the false rail
otherwise (`Cslib.Digital.DualRailNetlist.mem_risingWires_pair`). So the number of `0 → 1`
transitions per cycle is the number of pairs
(`Cslib.Digital.DualRailNetlist.card_risingWires`).

**Relation to the source.** Tiri and Verbauwhede state that "each compound gate has exactly one
output transition" per cycle ([TiriVerbauwhede2004], §3.3), under the hypotheses that the
registers switch once per cycle, the inputs are precharged to `0` and the gates are the positive
compound `AND`/`OR` gates; here these are the validity of the state and inputs, the precharge
phase and the conditions of `isWDDL`. The results here are not that statement but steps toward
it, about settled values: the model samples each wire twice per cycle, once settled after the
precharge phase and once settled after the evaluation phase, and counts the wires that differ
between the two samples. It has no arrival times and so no intermediate transitions; that no
wire switches more than once within a phase, the source's statement about time (with its remark
that input arrival times cause no glitches), is not proved here and remains a separate
goal (#14707).

## Main definitions

* `Cslib.Digital.Netlist.precharge`, `Cslib.Digital.RailPair`, `Cslib.Digital.DualRailNetlist`,
  `Cslib.Digital.DualRailNetlist.isWDDL`.
* `Cslib.Digital.DualRailNetlist.InputsValid`, `Cslib.Digital.DualRailNetlist.StateValid`: valid
  dual-rail inputs and state.
* `Cslib.Digital.risingWires`: the wires that rise from one list of values to another.

## Main results

* `Cslib.Digital.DualRailNetlist.valid_signals`: every pair ends the evaluation phase valid.
* `Cslib.Digital.DualRailNetlist.stateValid_step`: the next state is valid.
* `Cslib.Digital.DualRailNetlist.mem_risingWires_pair`: exactly one wire of each pair rises, the
  rail selected by the data.
* `Cslib.Digital.DualRailNetlist.card_risingWires`: the number of rising wires is the number of
  pairs.
* `Cslib.Digital.DualRailNetlist.sum_risingWires`: a weighted count of the rising wires, one
  weight per pair, chosen by the data.

## References

* [K. Tiri, I. Verbauwhede, *A Logic Level Design Methodology for a Secure DPA Resistant ASIC or
  FPGA Implementation*, §3.1-§3.4][TiriVerbauwhede2004]
-/

@[expose] public section

namespace Cslib.Digital

open Cslib.Circuits (evalCode evalCodeStep)

/-- The De Morgan dual of a positive gate: `AND` for `OR` and `OR` for `AND`; other gates have
none. -/
def Op.dual : Op → Option Op
  | .and => some .or
  | .or => some .and
  | _ => none

/-- The two rails of a dual-rail signal, as signal numbers: the true rail `t` and the false rail
`f`. -/
structure RailPair where
  /-- The true rail. -/
  t : ℕ
  /-- The false rail. -/
  f : ℕ
  deriving DecidableEq, Repr

/-- The wires `w` that rise from the values `before` to the values `after`, among the first `n`:
`before[w] = 0` and `after[w] = 1`. -/
def risingWires (n : ℕ) (before after : List Bool) : Finset ℕ :=
  (Finset.range n).filter fun w => before.getD w false = false ∧ after.getD w false = true

namespace Netlist

variable (N : Netlist)

/-- A netlist is **positive** when all its gates are `AND` or `OR` gates. -/
def isPositive : Bool := N.gates.all fun g => g.1 == .and || g.1 == .or

private theorem getD_evalCode_zero (gs : List (Op × List ℕ))
    (hgs : gs.all (fun g => g.1 == .and || g.1 == .or) = true) :
    ∀ E : List Bool, (∀ w, E.getD w false = false) →
      ∀ w, (evalCode interpretation false E gs).getD w false = false := by
  induction gs with
  | nil => exact fun E hE => hE
  | cons g gs ih =>
    intro E hE
    obtain ⟨op, args⟩ := g
    simp only [List.all_cons, Bool.and_eq_true] at hgs
    refine ih hgs.2 _ fun w => ?_
    have hA (i : ℕ) : (args[i]?.elim false fun w => E[w]?.getD false) = false := by
      cases args[i]? with
      | none => rfl
      | some w => simpa [List.getD_eq_getElem?_getD] using hE w
    simp only [evalCodeStep, List.getD_append_singleton]
    split_ifs
    · exact hE w
    · rcases (Bool.or_eq_true _ _).mp hgs.1 with h | h <;> rw [beq_iff_eq] at h <;> subst h <;>
        simp [interpretation, hA]
    · rfl

/-- The values of all signals in the precharge phase: the inputs and the flip-flop outputs are
`0`. -/
def precharge : List Bool := N.signals (fun _ => false) (fun _ => false)

/-- **Precharge**: with the inputs and the flip-flop outputs at `0`, every wire of a positive
netlist is `0`. -/
theorem getD_precharge (h : N.isPositive = true) (w : ℕ) :
    N.precharge.getD w false = false := by
  refine getD_evalCode_zero N.gates h _ (fun w => ?_) w
  rw [List.getD_ofFn_append]
  split_ifs <;> rfl

/-- **No wire rises in the precharge phase**: from any values to the precharge values of a
positive netlist, no wire goes from `0` to `1`. -/
theorem risingWires_precharge (h : N.isPositive = true) (n : ℕ) (E : List Bool) :
    risingWires n E N.precharge = ∅ := by
  refine Finset.filter_false_of_mem fun w _ => ?_
  rw [N.getD_precharge h]
  simp

end Netlist

/-- A netlist with rail pairs among its signals. -/
structure DualRailNetlist where
  /-- The netlist. -/
  netlist : Netlist
  /-- The rail pairs. -/
  pairs : List RailPair
  deriving DecidableEq, Repr

namespace DualRailNetlist

variable (D : DualRailNetlist)

/-- All rails, in order: the true and the false rail of each pair. -/
def rails : List ℕ := D.pairs.flatMap fun p => [p.t, p.f]

/-- Whether the wires `a` and `b` are the two rails of one pair, in either order. -/
def isRailPair (a b : ℕ) : Bool := D.pairs.contains ⟨a, b⟩ || D.pairs.contains ⟨b, a⟩

/-- Whether gates `j` and `j'` form a compound gate: gate `j` is `AND(a, b)` and gate `j'` is
`OR(a', b')`, or `OR` and `AND`, with `a, a'` and `b, b'` the rails of pairs in either order.
The operands of gate `j'` may also be written in the other order, `(b', a')`: `AND` and `OR`
are commutative, so the checker does not depend on the order of interchangeable pins. -/
def isCompound (j j' : ℕ) : Bool :=
  match D.netlist.gates[j]?, D.netlist.gates[j']? with
  | some (op, [a, b]), some (op', [c, d]) =>
    op.dual == some op' &&
      (D.isRailPair a c && D.isRailPair b d || D.isRailPair a d && D.isRailPair b c)
  | _, _ => false

/-- Whether a pair is a pair of inputs, a differential register (two flip-flop outputs whose
inputs `D` are the rails of a pair) or a compound gate. -/
def isPairOK (p : RailPair) : Bool :=
  let N := D.netlist
  let s := N.inputs + N.regs
  (p.t < N.inputs && p.f < N.inputs) ||
  (N.inputs ≤ p.t && N.inputs ≤ p.f && p.t < s && p.f < s &&
    D.isRailPair (N.next.getD (p.t - N.inputs) 0) (N.next.getD (p.f - N.inputs) 0)) ||
  (s ≤ p.t && s ≤ p.f && D.isCompound (p.t - s) (p.f - s))

/-- **A WDDL netlist**: well formed and positive, every signal on exactly one rail of one pair,
and every pair a pair of inputs, a differential register or a compound gate. -/
def isWDDL : Bool :=
  D.netlist.WellFormed && D.netlist.isPositive && decide D.rails.Nodup &&
    D.rails.all (· < D.netlist.signalCount) &&
    (List.range D.netlist.signalCount).all D.rails.contains && D.pairs.all D.isPairOK

/-- Values in which every pair is valid: its false rail is the complement of its true rail. -/
def Valid (E : List Bool) : Prop := ∀ p ∈ D.pairs, E.getD p.f false = !E.getD p.t false

/-- **Valid dual-rail inputs**: every pair of inputs is in a valid state. -/
def InputsValid (u : BitString D.netlist.inputs) : Prop :=
  ∀ p ∈ D.pairs, p.t < D.netlist.inputs → p.f < D.netlist.inputs →
    (List.ofFn u).getD p.f false = !(List.ofFn u).getD p.t false

/-- **A valid dual-rail state**: every pair of flip-flop outputs is in a valid state. -/
def StateValid (x : BitString D.netlist.regs) : Prop :=
  ∀ p ∈ D.pairs, D.netlist.inputs ≤ p.t → D.netlist.inputs ≤ p.f →
    p.t < D.netlist.inputs + D.netlist.regs → p.f < D.netlist.inputs + D.netlist.regs →
    (List.ofFn x).getD (p.f - D.netlist.inputs) false =
      !(List.ofFn x).getD (p.t - D.netlist.inputs) false

variable {D}

private theorem valid_of_isRailPair {E : List Bool} {m : ℕ}
    (hE : ∀ p ∈ D.pairs, max p.t p.f < m → E.getD p.f false = !E.getD p.t false)
    {a b : ℕ} (h : D.isRailPair a b = true) (hm : max a b < m) :
    E.getD b false = !E.getD a false := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact hE _ (List.contains_iff_mem.1 h) hm
  · rw [hE _ (List.contains_iff_mem.1 h) (by simpa [max_comm] using hm), Bool.not_not]

private theorem isCompound_eq_true {j j' : ℕ} (h : D.isCompound j j' = true) :
    ∃ op op' a b a' b', D.netlist.gates[j]? = some (op, [a, b]) ∧
      (D.netlist.gates[j']? = some (op', [a', b']) ∨
        D.netlist.gates[j']? = some (op', [b', a'])) ∧ op.dual = some op' ∧
      D.isRailPair a a' = true ∧ D.isRailPair b b' = true := by
  unfold isCompound at h
  split at h
  · rename_i op a b op' c d h1 h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.2 with h' | h'
    · exact ⟨op, op', a, b, c, d, h1, .inl h2, h.1, h'.1, h'.2⟩
    · exact ⟨op, op', a, b, d, c, h1, .inr h2, h.1, h'.1, h'.2⟩
  · simp at h

/-- The value of a two-operand gate on wire `w`: its operation on the values of its operands,
which are earlier wires. -/
private theorem getD_signals_gate (hw : D.netlist.WellFormed = true) (u : BitString _)
    (x : BitString _) {w : ℕ} (hs : D.netlist.inputs + D.netlist.regs ≤ w) {op : Op} {a b : ℕ}
    (hg : D.netlist.gates[w - (D.netlist.inputs + D.netlist.regs)]? = some (op, [a, b])) :
    (D.netlist.signals u x).getD w false =
        interpretation op
          (fun i => [a, b][i.val]?.elim false ((D.netlist.signals u x).getD · false)) ∧
      a < w ∧ b < w := by
  have hc := (Circuits.codeCheck_eq_true_iff.1 ((Bool.and_eq_true _ _).mp hw).1)
  have hlen : (List.ofFn u ++ List.ofFn x).length = D.netlist.inputs + D.netlist.regs := by simp
  have hv := Circuits.getD_evalCode interpretation false (List.ofFn u ++ List.ofFn x)
    (hlen ▸ hc) hg
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.1 hg
  have hr := (hc.getElem _ hj).2
  rw [hgj] at hr
  have ha := hr a (by simp)
  have hb := hr b (by simp)
  refine ⟨?_, by omega, by omega⟩
  rw [hlen, Nat.add_sub_cancel' hs] at hv
  exact hv

private theorem getD_append_ofFn_left {k n : ℕ} (u : BitString k) (x : BitString n) {w : ℕ}
    (hw : w < k) : (List.ofFn u ++ List.ofFn x).getD w false = (List.ofFn u).getD w false :=
  List.getD_append _ _ _ _ (by simpa using hw)

private theorem getD_append_ofFn_right {k n : ℕ} (u : BitString k) (x : BitString n) {w : ℕ}
    (hw : k ≤ w) :
    (List.ofFn u ++ List.ofFn x).getD w false = (List.ofFn x).getD (w - k) false := by
  rw [List.getD_append_right _ _ _ _ (by simpa using hw), List.length_ofFn]

/-- **The evaluation phase ends valid**: in a WDDL netlist with valid dual-rail inputs and state,
every pair is in a valid state. The proof is by induction on the larger rail of a pair: a
compound gate reads pairs on smaller rails, and `OR(!a, !b) = !AND(a, b)`. -/
theorem valid_signals (h : D.isWDDL = true) {u : BitString D.netlist.inputs}
    {x : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x) :
    D.Valid (D.netlist.signals u x) := by
  simp only [isWDDL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hwf, -⟩, -⟩, -⟩, -⟩, hok⟩ := h
  have hsrc (w : ℕ) (hw : w < D.netlist.inputs + D.netlist.regs) :
      (D.netlist.signals u x).getD w false = (List.ofFn u ++ List.ofFn x).getD w false :=
    Circuits.getD_evalCode_of_lt _ _ _ _ (by simpa using hw)
  suffices H : ∀ m, ∀ p ∈ D.pairs, max p.t p.f < m →
      (D.netlist.signals u x).getD p.f false = !(D.netlist.signals u x).getD p.t false from
    fun p hp => H _ p hp (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro p hp hm
    have hpk := hok p hp
    simp only [isPairOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpk
    rcases hpk with (⟨h1, h2⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩) | ⟨⟨h1, h2⟩, hc⟩
    · rw [hsrc _ (by omega), hsrc _ (by omega), getD_append_ofFn_left _ _ h1,
        getD_append_ofFn_left _ _ h2]
      exact hu p hp h1 h2
    · rw [hsrc _ h3, hsrc _ h4, getD_append_ofFn_right _ _ h1, getD_append_ofFn_right _ _ h2]
      exact hx p hp h1 h2 h3 h4
    · obtain ⟨op, op', a, b, a', b', hg, hg', hd, ha, hb⟩ := isCompound_eq_true hc
      obtain ⟨vt, hat, hbt⟩ := getD_signals_gate hwf u x h1 hg
      rcases hg' with hg' | hg'
      all_goals
        obtain ⟨vf, haf, hbf⟩ := getD_signals_gate hwf u x h2 hg'
        have hA := valid_of_isRailPair ih ha (by omega)
        have hB := valid_of_isRailPair ih hb (by omega)
        rw [vt, vf]
        simp only [List.getD_eq_getElem?_getD] at hA hB
        cases op <;> cases op' <;> simp [Op.dual] at hd <;>
          simp [interpretation, hA, hB, Bool.and_comm, Bool.or_comm]

/-- **The registers switch between valid states**: in a WDDL netlist with valid dual-rail inputs
and state, the next state is valid. -/
theorem stateValid_step (h : D.isWDDL = true) {u : BitString D.netlist.inputs}
    {x : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x) :
    D.StateValid (D.netlist.step u x) := by
  have hv := valid_signals h hu hx
  simp only [isWDDL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro p hp h1 h2 h5 h6
  have hpk := h.2 p hp
  simp only [isPairOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpk
  rcases hpk with (⟨-, h2'⟩ | ⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, hr⟩) | ⟨⟨h7, -⟩, -⟩
  · omega
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_ofFn, List.getElem_ofFn]
    simp only [Netlist.step]
    rcases (Bool.or_eq_true _ _).mp hr with hr | hr
    · exact hv _ (List.contains_iff_mem.1 hr)
    · rw [hv _ (List.contains_iff_mem.1 hr), Bool.not_not]
  · omega

/-- The rails of a pair of a WDDL netlist are signals of the netlist. -/
theorem lt_signalCount (h : D.isWDDL = true) {p : RailPair} (hp : p ∈ D.pairs) :
    p.t < D.netlist.signalCount ∧ p.f < D.netlist.signalCount := by
  simp only [isWDDL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hlt := h.1.1.2
  exact ⟨hlt _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩),
    hlt _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)⟩

/-- The rails of a WDDL netlist are exactly its signals, each once. -/
private theorem rails_toFinset (h : D.isWDDL = true) :
    D.rails.Nodup ∧ D.rails.toFinset = Finset.range D.netlist.signalCount := by
  simp only [isWDDL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, hnd⟩, hlt⟩, hcov⟩, -⟩ := h
  refine ⟨hnd, Finset.ext fun w => ?_⟩
  simp only [List.mem_toFinset, Finset.mem_range]
  exact ⟨hlt w, fun hw => List.contains_iff_mem.1 (hcov w (List.mem_range.2 hw))⟩

/-- A sum over the signals of a WDDL netlist is a sum over its pairs. -/
private theorem sum_range_eq_sum_pairs {M : Type*} [AddCommMonoid M] (h : D.isWDDL = true)
    (g : ℕ → M) :
    ∑ w ∈ Finset.range D.netlist.signalCount, g w =
      (D.pairs.map fun p => g p.t + g p.f).sum := by
  obtain ⟨hnd, hfs⟩ := rails_toFinset h
  rw [← hfs, List.sum_toFinset _ hnd, rails]
  induction D.pairs with
  | nil => rfl
  | cons p ps ih => simp [ih, add_assoc]

/-- **The switching theorem**: in a WDDL netlist with valid dual-rail inputs and state, exactly
one wire of each pair rises from the precharge phase to the evaluation phase: the true rail if
the pair's value is `1`, and the false rail otherwise. This compares the settled values of the
two phases; it is a step toward the one-transition statement of [TiriVerbauwhede2004], §3.3,
which also excludes intermediate transitions within a phase (see the module docstring). -/
theorem mem_risingWires_pair (h : D.isWDDL = true) {u : BitString D.netlist.inputs}
    {x : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x) {p : RailPair}
    (hp : p ∈ D.pairs) :
    (p.t ∈ risingWires D.netlist.signalCount D.netlist.precharge (D.netlist.signals u x) ↔
        (D.netlist.signals u x).getD p.t false = true) ∧
      (p.f ∈ risingWires D.netlist.signalCount D.netlist.precharge (D.netlist.signals u x) ↔
        (D.netlist.signals u x).getD p.t false = false) := by
  have hpos : D.netlist.isPositive = true := by
    simp only [isWDDL, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  have hlt := lt_signalCount h hp
  simp only [risingWires, Finset.mem_filter, Finset.mem_range, D.netlist.getD_precharge hpos,
    true_and, hlt.1, hlt.2, valid_signals h hu hx p hp]
  cases (D.netlist.signals u x).getD p.t false <;> simp

/-- **The weighted count of the rising wires**: in a WDDL netlist with valid dual-rail inputs and
state, a sum of weights `c w` over the wires that rise from the precharge phase to the evaluation
phase has one term per pair, the weight of its true rail if the pair's value is `1` and of its
false rail otherwise. -/
theorem sum_risingWires {M : Type*} [AddCommMonoid M] (h : D.isWDDL = true)
    {u : BitString D.netlist.inputs} {x : BitString D.netlist.regs} (hu : D.InputsValid u)
    (hx : D.StateValid x) (c : ℕ → M) :
    ∑ w ∈ risingWires D.netlist.signalCount (D.netlist.precharge) (D.netlist.signals u x),
        c w =
      (D.pairs.map fun p =>
        if (D.netlist.signals u x).getD p.t false then c p.t else c p.f).sum := by
  have hpos : D.netlist.isPositive = true := by
    simp only [isWDDL, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  have hv := valid_signals h hu hx
  rw [risingWires, Finset.sum_filter]
  simp only [D.netlist.getD_precharge hpos, true_and]
  rw [sum_range_eq_sum_pairs h]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [hv p hp]
  cases (D.netlist.signals u x).getD p.t false <;> simp

/-- **The number of rising wires**: in a WDDL netlist with valid dual-rail inputs and state, the
number of `0 → 1` transitions from the precharge phase to the evaluation phase is the number of
pairs, whatever the data. It counts the one rising wire of each pair of
`Cslib.Digital.DualRailNetlist.mem_risingWires_pair`, between the settled values of the two
phases (a step toward [TiriVerbauwhede2004], §3.3; see the module docstring). -/
theorem card_risingWires (h : D.isWDDL = true) {u : BitString D.netlist.inputs}
    {x : BitString D.netlist.regs} (hu : D.InputsValid u) (hx : D.StateValid x) :
    (risingWires D.netlist.signalCount (D.netlist.precharge) (D.netlist.signals u x)).card =
      D.pairs.length := by
  rw [Finset.card_eq_sum_ones, sum_risingWires h hu hx]
  simp

end DualRailNetlist

end Cslib.Digital
