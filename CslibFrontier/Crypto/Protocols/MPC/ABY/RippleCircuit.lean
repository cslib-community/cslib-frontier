/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Computability.Circuit.Topology
import CslibFrontier.Computability.Circuit.Program

/-!
# Explicit Kolesnikov–Schneider `k`-Bit Ripple-Carry Adder and `Y2A` Circuits

Constructs explicit straight-line Boolean circuits over `Cslib.Circuits.fullSignature 2 Bool`
(`fullInterpretation`) for the ABY garbled-circuit share conversions of Demmler, Schneider, and
Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections IV-C, IV-D, IV-F, pp. 7–8; addresses
#13261):

1. **Kolesnikov–Schneider 1-AND-gate ripple-carry adder (`rippleAddCircuit k`)**: `5 * k + 1`
   gates (`1` initial `false` carry gate plus `k` uniform 5-gate stages, with exactly `k` binary
   AND gates total, matching [KolesnikovSchneider2008]), evaluating to `ABY.rippleAdd a b` on
   `Fin.append a b` (`eval_rippleAddCircuit`) and computing addition in `ZMod (2 ^ k)` under
   `Cslib.BitString.equivZModPow2` (`equivZModPow2_eval_rippleAddCircuit`).
2. **Garbled `Y2A` decode-and-add circuit (`y2aAdderCircuit k`)**: prepends `k` XOR gates
   recovering `p₀ + c₁` from `P₀`'s permutation bits `p₀` and `P₁`'s active colour bits `c₁`,
   followed by `rippleAddCircuit k` adding `P₀`'s mask bits `r` (`6 * k + 1` gates total, `k`
   AND gates; `eval_y2aAdderCircuit`).
3. **Output-wire invariants for non-decoding Yao privacy**: both circuits have pairwise distinct
   output wires (`injective_outputs_rippleAddCircuit`, `injective_outputs_y2aAdderCircuit`) that
   are terminal — never read as inputs to any gate (`terminal_outputs_rippleAddCircuit`,
   `terminal_outputs_y2aAdderCircuit`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.isAndOp`, `Cslib.Crypto.Protocols.MPC.ABY.andGateCount`:
  binary AND gate predicate and counter on `fullSignature 2 Bool` programs.
* `Cslib.Crypto.Protocols.MPC.ABY.rippleAddCircuit`: explicit `k`-bit Kolesnikov–Schneider
  ripple-carry adder circuit (`5 * k + 1` gates, `k` AND gates).
* `Cslib.Crypto.Protocols.MPC.ABY.y2aAdderCircuit`: explicit `k`-bit decode-and-add circuit for
  garbled `Y2A` (`6 * k + 1` gates, `k` AND gates).

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.eval_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.equivZModPow2_eval_rippleAddCircuit`: functional correctness of
  `rippleAddCircuit`.
* `Cslib.Crypto.Protocols.MPC.ABY.injective_outputs_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.terminal_outputs_rippleAddCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.andGateCount_rippleAddCircuit`: output-wire invariants and
  exact AND-gate count of `rippleAddCircuit`.
* `Cslib.Crypto.Protocols.MPC.ABY.eval_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.injective_outputs_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.terminal_outputs_y2aAdderCircuit`,
  `Cslib.Crypto.Protocols.MPC.ABY.andGateCount_y2aAdderCircuit`: correctness, output-wire
  invariants, and AND-gate count of `y2aAdderCircuit`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-C, IV-D,
  and IV-F (pp. 7–8).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Circuits

/-- Decidable check whether an operation in `fullSignature 2 Bool` is binary conjunction (`&&`). -/
@[expose] def isAndOp : (fullSignature 2 Bool).Op → Bool
  | .con _ => false
  | .fn f => decide (f ![false, false] = false ∧ f ![false, true] = false ∧
      f ![true, false] = false ∧ f ![true, true] = true)

/-- Number of binary AND gates in a `fullSignature 2 Bool` straight-line program. -/
@[expose] def andGateCount {n g : ℕ} (p : Program (fullSignature 2 Bool) n g) : ℕ :=
  p.foldl (fun acc line => acc + if isAndOp line.op then 1 else 0) 0

/-- Embed a wire from a `g`-gate namespace into a `g'`-gate namespace (`g ≤ g'`). -/
@[expose] def widenWire {n g g' : ℕ} (h : g ≤ g') : Wire n g → Wire n g'
  | .input i => .input i
  | .gate j => .gate ⟨j.val, j.isLt.trans_le h⟩

private theorem trace_widenWire_gate {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (l : Line (fullSignature 2 Bool) n g) (x : Fin n → Bool) (w : Wire n g) :
    (p.gate l).trace (fullInterpretation (k := 2)) x (widenWire (Nat.le_succ g) w) =
      p.trace (fullInterpretation (k := 2)) x w := by
  have hcast : widenWire (Nat.le_succ g) w = w.castSucc := by cases w <;> rfl
  rw [hcast, Program.trace_gate_castSucc]

private theorem widenWire_trans {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (w : Wire n a) :
    widenWire (hab.trans hbc) w = widenWire hbc (widenWire hab w) := by
  cases w <;> rfl

/-- Append one 5-gate Kolesnikov–Schneider full-adder stage to `p` reading input wires `wa, wb`
and carry wire `wc`:
* gate `g`: `t₁ = wa ⊕ wc`
* gate `g + 1`: `t₂ = wb ⊕ wc`
* gate `g + 2`: `sum = t₁ ⊕ wb = wa ⊕ wb ⊕ wc` (terminal output gate)
* gate `g + 3`: `t₃ = t₁ ∧ t₂` (single AND gate)
* gate `g + 4`: `carry' = wc ⊕ t₃ = fullAdderCarry wa wb wc` -/
@[expose] def appendFullAdderStage {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (wa wb wc : Wire n g) : Program (fullSignature 2 Bool) n (g + 5) :=
  let xorOp : (fullSignature 2 Bool).Op := .fn fun v => xor (v 0) (v 1)
  let andOp : (fullSignature 2 Bool).Op := .fn fun v => v 0 && v 1
  let p1 := p.gate ⟨xorOp, ![wa, wc]⟩
  let p2 := p1.gate ⟨xorOp, ![widenWire (by omega) wb, widenWire (by omega) wc]⟩
  let p3 := p2.gate ⟨xorOp, ![.gate ⟨g, by omega⟩, widenWire (by omega) wb]⟩
  let p4 := p3.gate ⟨andOp, ![.gate ⟨g, by omega⟩, .gate ⟨g + 1, by omega⟩]⟩
  p4.gate ⟨xorOp, ![widenWire (by omega) wc, .gate ⟨g + 3, by omega⟩]⟩

private theorem trace_appendFullAdderStage_old {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (wa wb wc : Wire n g) (x : Fin n → Bool) (w : Wire n g) :
    (appendFullAdderStage p wa wb wc).trace (fullInterpretation (k := 2)) x
        (widenWire (by omega) w) =
      p.trace (fullInterpretation (k := 2)) x w := by
  rw [widenWire_trans (b := g + 4) (by omega) (by omega) w,
    widenWire_trans (b := g + 3) (by omega) (by omega) w,
    widenWire_trans (b := g + 2) (by omega) (by omega) w,
    widenWire_trans (b := g + 1) (by omega) (by omega) w]
  unfold appendFullAdderStage
  simp only [trace_widenWire_gate]

private theorem trace_appendFullAdderStage_sum_carry {n g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (wa wb wc : Wire n g) (x : Fin n → Bool) :
    (appendFullAdderStage p wa wb wc).trace (fullInterpretation (k := 2)) x
        (.gate ⟨g + 2, by omega⟩) =
        fullAdderSum (p.trace (fullInterpretation (k := 2)) x wa)
          (p.trace (fullInterpretation (k := 2)) x wb)
          (p.trace (fullInterpretation (k := 2)) x wc) ∧
      (appendFullAdderStage p wa wb wc).trace (fullInterpretation (k := 2)) x
        (.gate ⟨g + 4, by omega⟩) =
        fullAdderCarry (p.trace (fullInterpretation (k := 2)) x wa)
          (p.trace (fullInterpretation (k := 2)) x wb)
          (p.trace (fullInterpretation (k := 2)) x wc) := by
  set I := fullInterpretation (k := 2) (Carrier := Bool)
  set va := p.trace I x wa
  set vb := p.trace I x wb
  set vc := p.trace I x wc
  let xorOp : (fullSignature 2 Bool).Op := .fn fun v => xor (v 0) (v 1)
  let andOp : (fullSignature 2 Bool).Op := .fn fun v => v 0 && v 1
  let p1 := p.gate ⟨xorOp, ![wa, wc]⟩
  let p2 := p1.gate ⟨xorOp, ![widenWire (by omega) wb, widenWire (by omega) wc]⟩
  let p3 := p2.gate ⟨xorOp, ![.gate ⟨g, by omega⟩, widenWire (by omega) wb]⟩
  let p4 := p3.gate ⟨andOp, ![.gate ⟨g, by omega⟩, .gate ⟨g + 1, by omega⟩]⟩
  have h1 : p1.trace I x (.gate (Fin.last g)) = xor va vc := by
    rw [p.trace_gate_last]
    rfl
  have h2 : p2.trace I x (.gate (Fin.last (g + 1))) = xor vb vc := by
    rw [p1.trace_gate_last]
    simp [p1, I, fullInterpretation, xorOp, trace_widenWire_gate, vb, vc]
  have hg0_2 : p2.trace I x (.gate ⟨g, by omega⟩) = xor va vc :=
    (p1.trace_gate_castSucc _ I x (.gate (Fin.last g))).trans h1
  have h3 : p3.trace I x (.gate (Fin.last (g + 2))) = fullAdderSum va vb vc := by
    rw [p2.trace_gate_last, widenWire_trans (b := g + 1) (by omega) (by omega) wb]
    simp only [p2, p1, I, fullInterpretation, xorOp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hg0_2, trace_widenWire_gate]
    change xor (xor va vc) vb = fullAdderSum va vb vc
    cases va <;> cases vb <;> cases vc <;> rfl
  have h4 : p4.trace I x (.gate (Fin.last (g + 3))) = (xor va vc && xor vb vc) := by
    rw [p3.trace_gate_last]
    have hg0_3 : p3.trace I x (.gate ⟨g, by omega⟩) = xor va vc :=
      (p2.trace_gate_castSucc _ I x (.gate ⟨g, by omega⟩)).trans hg0_2
    have hg1_3 : p3.trace I x (.gate ⟨g + 1, by omega⟩) = xor vb vc :=
      (p2.trace_gate_castSucc _ I x (.gate (Fin.last (g + 1)))).trans h2
    simp [I, fullInterpretation, andOp, hg0_3, hg1_3]
  constructor
  · exact (p4.trace_gate_castSucc _ I x (.gate ⟨g + 2, by omega⟩)).trans
      ((p3.trace_gate_castSucc _ I x (.gate (Fin.last (g + 2)))).trans h3)
  · change (p4.gate _).trace I x (.gate (Fin.last (g + 4))) = fullAdderCarry va vb vc
    rw [p4.trace_gate_last, widenWire_trans (b := g + 3) (by omega) (by omega) wc,
      widenWire_trans (b := g + 2) (by omega) (by omega) wc,
      widenWire_trans (b := g + 1) (by omega) (by omega) wc]
    simp only [I, fullInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, p4, p3, p2, p1, trace_widenWire_gate, vc, fullAdderCarry]
    exact congrArg (xor vc) h4

private theorem andGateCount_appendFullAdderStage {n g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (wa wb wc : Wire n g) :
    andGateCount (appendFullAdderStage p wa wb wc) = andGateCount p + 1 := by
  simp only [appendFullAdderStage, andGateCount, Program.foldl_gate]
  have h0 : isAndOp (.fn fun v => xor (v 0) (v 1)) = false := by decide
  have h1 : isAndOp (.fn fun v => v 0 && v 1) = true := by decide
  simp [h0, h1]

private theorem wire_ne_gate_of_widen {n m m' t : ℕ} (hm : m ≤ m') {w : Wire n m}
    (hw : ∀ h : t < m, w ≠ .gate ⟨t, h⟩) (ht' : t < m') : widenWire hm w ≠ .gate ⟨t, ht'⟩ := by
  cases w with
  | input _ =>
    intro h
    cases h
  | gate k =>
    intro h
    have hk : k.val = t := congrArg (fun | .gate u => u.val | .input _ => 0) h
    exact hw (hk ▸ k.isLt) (by cases hk; rfl)

private theorem lines_wires_ne_gate_step {n m t : ℕ} (q : Program (fullSignature 2 Bool) n m)
    (l : Line (fullSignature 2 Bool) n m) (ht' : t < m + 1)
    (hq : ∀ (h : t < m) (u : Fin m) s', (q.lines u).wires s' ≠ .gate ⟨t, h⟩)
    (hl : ∀ (h : t < m) s', l.wires s' ≠ .gate ⟨t, h⟩) (u : Fin (m + 1))
    (s' : Fin ((fullSignature 2 Bool).Arity ((q.gate l).lines u).op)) :
    ((q.gate l).lines u).wires s' ≠ .gate ⟨t, ht'⟩ := by
  refine Fin.lastCases ?_ ?_ u s'
  · intro s'
    revert s'
    rw [Program.lines_gate_last]
    intro s'
    change (l.wires s').castSucc ≠ .gate ⟨t, ht'⟩
    cases hw : l.wires s' with
    | input _ =>
      intro h
      cases h
    | gate k =>
      intro h
      have hk : k.val = t := congrArg (fun | .gate v => v.val | .input _ => 0) h
      exact hl (hk ▸ k.isLt) s' (hw.trans (by cases hk; rfl))
  · intro u' s'
    revert s'
    rw [Program.lines_gate_castSucc]
    intro s'
    change ((q.lines u').wires s').castSucc ≠ .gate ⟨t, ht'⟩
    cases hw : (q.lines u').wires s' with
    | input _ =>
      intro h
      cases h
    | gate k =>
      intro h
      have hk : k.val = t := congrArg (fun | .gate v => v.val | .input _ => 0) h
      exact hq (hk ▸ k.isLt) u' s' (hw.trans (by cases hk; rfl))

private theorem pair_wires_ne_gate {n m t : ℕ} {w0 w1 : Wire n m} {ht' : t < m}
    (h0 : w0 ≠ .gate ⟨t, ht'⟩) (h1 : w1 ≠ .gate ⟨t, ht'⟩) (s' : Fin 2) :
    (![w0, w1] : Fin 2 → Wire n m) s' ≠ .gate ⟨t, ht'⟩ := by
  fin_cases s' <;> assumption

private theorem lines_wires_ne_of_appendFullAdderStage {n g : ℕ}
    (p : Program (fullSignature 2 Bool) n g) (wa wb wc : Wire n g) {t : ℕ} (ht : t < g + 5)
    (hprev : ∀ (h : t < g) (j : Fin g) s, (p.lines j).wires s ≠ .gate ⟨t, h⟩)
    (hwa : ∀ h : t < g, wa ≠ .gate ⟨t, h⟩) (hwb : ∀ h : t < g, wb ≠ .gate ⟨t, h⟩)
    (hwc : ∀ h : t < g, wc ≠ .gate ⟨t, h⟩) (hne0 : t ≠ g) (hne1 : t ≠ g + 1) (hne3 : t ≠ g + 3)
    (j : Fin (g + 5))
    (s : Fin ((fullSignature 2 Bool).Arity ((appendFullAdderStage p wa wb wc).lines j).op)) :
    ((appendFullAdderStage p wa wb wc).lines j).wires s ≠ .gate ⟨t, ht⟩ := by
  have hgne {m : ℕ} (a : ℕ) (ha : a < m) (ht' : t < m) (hne : t ≠ a) :
      (.gate ⟨a, ha⟩ : Wire n m) ≠ .gate ⟨t, ht'⟩ := fun h =>
    hne (congrArg (fun | .gate v => v.val | .input _ => 0) h).symm
  dsimp only [appendFullAdderStage] at s ⊢
  refine lines_wires_ne_gate_step _ _ ht ?_ ?_ j s
  · intro ht4
    refine lines_wires_ne_gate_step _ _ ht4 ?_ ?_
    · intro ht3
      refine lines_wires_ne_gate_step _ _ ht3 ?_ ?_
      · intro ht2
        refine lines_wires_ne_gate_step _ _ ht2 ?_ ?_
        · intro ht1
          refine lines_wires_ne_gate_step _ _ ht1 hprev ?_
          exact fun ht0 => pair_wires_ne_gate (hwa ht0) (hwc ht0)
        · exact fun ht1 => pair_wires_ne_gate (wire_ne_gate_of_widen _ hwb ht1)
            (wire_ne_gate_of_widen _ hwc ht1)
      · exact fun ht2 => pair_wires_ne_gate (hgne g _ ht2 hne0)
          (wire_ne_gate_of_widen _ hwb ht2)
    · exact fun ht3 => pair_wires_ne_gate (hgne g _ ht3 hne0) (hgne (g + 1) _ ht3 hne1)
  · exact fun ht4 => pair_wires_ne_gate (wire_ne_gate_of_widen _ hwc ht4)
      (hgne (g + 3) _ ht4 hne3)

/-- Append `m ≤ k` consecutive 5-gate Kolesnikov–Schneider full-adder stages to a base program
whose gate `g₀` holds the initial carry bit `false`. -/
@[expose] def appendRippleStages {n g₀ : ℕ} (p : Program (fullSignature 2 Bool) n (g₀ + 1))
    (k : ℕ) (aWire bWire : Fin k → Wire n g₀) :
    (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) n (g₀ + 1 + 5 * m)
  | 0, _ => p
  | m + 1, hm =>
    let prev := appendRippleStages p k aWire bWire m (Nat.le_of_succ_le hm)
    appendFullAdderStage prev
      (widenWire (g' := g₀ + 1 + 5 * m) (by omega) (aWire ⟨m, hm⟩))
      (widenWire (g' := g₀ + 1 + 5 * m) (by omega) (bWire ⟨m, hm⟩))
      (.gate (gateCount := g₀ + 1 + 5 * m) ⟨g₀ + 5 * m, by omega⟩)

private theorem trace_appendRippleStages_old {n g₀ : ℕ}
    (p : Program (fullSignature 2 Bool) n (g₀ + 1)) (k : ℕ)
    (aWire bWire : Fin k → Wire n g₀) (x : Fin n → Bool) (w : Wire n (g₀ + 1)) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (appendRippleStages p k aWire bWire m hm).trace (fullInterpretation (k := 2)) x
          (widenWire (by omega) w) =
        p.trace (fullInterpretation (k := 2)) x w
  | 0, _ => by cases w <;> rfl
  | m + 1, hm => by
    rw [appendRippleStages, widenWire_trans (b := g₀ + 1 + 5 * m) (by omega) (by omega) w,
      trace_appendFullAdderStage_old]
    exact trace_appendRippleStages_old p k aWire bWire x w m (Nat.le_of_succ_le hm)

private theorem trace_appendRippleStages_base {n g₀ : ℕ}
    (p : Program (fullSignature 2 Bool) n (g₀ + 1)) (k : ℕ)
    (aWire bWire : Fin k → Wire n g₀) (x : Fin n → Bool) (w : Wire n g₀)
    (m : ℕ) (hm : m ≤ k) :
    (appendRippleStages p k aWire bWire m hm).trace (fullInterpretation (k := 2)) x
        (widenWire (by omega) w) =
      p.trace (fullInterpretation (k := 2)) x (widenWire (by omega) w) := by
  rw [widenWire_trans (b := g₀ + 1) (by omega) (by omega), trace_appendRippleStages_old]

private theorem trace_appendRippleStages_carry {n g₀ : ℕ}
    (p : Program (fullSignature 2 Bool) n (g₀ + 1)) (k : ℕ)
    (aWire bWire : Fin k → Wire n g₀) (x : Fin n → Bool)
    (hc0 : p.trace (fullInterpretation (k := 2)) x (.gate ⟨g₀, by omega⟩) = false) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (appendRippleStages p k aWire bWire m hm).trace (fullInterpretation (k := 2)) x
          (.gate ⟨g₀ + 5 * m, by omega⟩) =
        rippleCarry
          (fun j => p.trace (fullInterpretation (k := 2)) x (widenWire (by omega) (aWire j)))
          (fun j => p.trace (fullInterpretation (k := 2)) x (widenWire (by omega) (bWire j))) m
  | 0, _ => hc0
  | m + 1, hm => by
    have hprev := trace_appendRippleStages_carry p k aWire bWire x hc0 m (Nat.le_of_succ_le hm)
    have hstep := (trace_appendFullAdderStage_sum_carry
      (appendRippleStages p k aWire bWire m (Nat.le_of_succ_le hm))
      (widenWire (by omega) (aWire ⟨m, hm⟩))
      (widenWire (by omega) (bWire ⟨m, hm⟩))
      (.gate ⟨g₀ + 5 * m, by omega⟩) x).2
    simp only [appendRippleStages, rippleCarry, dite_eq_left (Nat.lt_of_succ_le hm)]
    have hidx : (⟨g₀ + 5 * (m + 1), by omega⟩ : Fin (g₀ + 1 + 5 * (m + 1))) =
        ⟨g₀ + 1 + 5 * m + 4, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hstep, trace_appendRippleStages_base, trace_appendRippleStages_base, hprev]

private theorem trace_appendRippleStages_sum {n g₀ : ℕ}
    (p : Program (fullSignature 2 Bool) n (g₀ + 1)) (k : ℕ)
    (aWire bWire : Fin k → Wire n g₀) (x : Fin n → Bool)
    (hc0 : p.trace (fullInterpretation (k := 2)) x (.gate ⟨g₀, by omega⟩) = false) :
    ∀ (m : ℕ) (hm : m ≤ k) (o : Fin m),
      (appendRippleStages p k aWire bWire m hm).trace (fullInterpretation (k := 2)) x
          (.gate ⟨g₀ + 5 * o.val + 3, by omega⟩) =
        rippleAdd
          (fun j => p.trace (fullInterpretation (k := 2)) x (widenWire (by omega) (aWire j)))
          (fun j => p.trace (fullInterpretation (k := 2)) x (widenWire (by omega) (bWire j)))
          ⟨o.val, by omega⟩
  | 0, _, o => o.elim0
  | m + 1, hm, o => by
    by_cases ho : o.val < m
    · have hcast : (.gate ⟨g₀ + 5 * o.val + 3, by omega⟩ : Wire n (g₀ + 1 + 5 * (m + 1))) =
          widenWire (by omega) (.gate ⟨g₀ + 5 * o.val + 3, by omega⟩ : Wire n (g₀ + 1 + 5 * m)) :=
        rfl
      rw [appendRippleStages, hcast, trace_appendFullAdderStage_old]
      exact trace_appendRippleStages_sum p k aWire bWire x hc0 m (Nat.le_of_succ_le hm) ⟨o.val, ho⟩
    · have hval : o.val = m := by omega
      have hprev := trace_appendRippleStages_carry p k aWire bWire x hc0 m (Nat.le_of_succ_le hm)
      have hstep := (trace_appendFullAdderStage_sum_carry
        (appendRippleStages p k aWire bWire m (Nat.le_of_succ_le hm))
        (widenWire (by omega) (aWire ⟨m, hm⟩))
        (widenWire (by omega) (bWire ⟨m, hm⟩))
        (.gate ⟨g₀ + 5 * m, by omega⟩) x).1
      have hidx : (⟨g₀ + 5 * o.val + 3, by omega⟩ : Fin (g₀ + 1 + 5 * (m + 1))) =
          ⟨g₀ + 1 + 5 * m + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [appendRippleStages, rippleAdd]
      rw [hidx, hstep, trace_appendRippleStages_base, trace_appendRippleStages_base, hprev]
      simp [hval]

private theorem andGateCount_appendRippleStages {n g₀ : ℕ}
    (p : Program (fullSignature 2 Bool) n (g₀ + 1)) (k : ℕ)
    (aWire bWire : Fin k → Wire n g₀) :
    ∀ (m : ℕ) (hm : m ≤ k),
      andGateCount (appendRippleStages p k aWire bWire m hm) = andGateCount p + m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [appendRippleStages, andGateCount_appendFullAdderStage,
      andGateCount_appendRippleStages p k aWire bWire m (Nat.le_of_succ_le hm)]
    omega

private theorem lines_wires_ne_sum_appendRippleStages {n g₀ : ℕ}
    (p : Program (fullSignature 2 Bool) n (g₀ + 1)) (k : ℕ)
    (aWire bWire : Fin k → Wire n g₀) (o : Fin k) :
    ∀ (m : ℕ) (hm : m ≤ k) (ht : g₀ + 5 * o.val + 3 < g₀ + 1 + 5 * m)
      (j : Fin (g₀ + 1 + 5 * m))
      (s : Fin ((fullSignature 2 Bool).Arity
        ((appendRippleStages p k aWire bWire m hm).lines j).op)),
      ((appendRippleStages p k aWire bWire m hm).lines j).wires s ≠
        .gate ⟨g₀ + 5 * o.val + 3, ht⟩
  | 0, _, ht, _, _ => by omega
  | m + 1, hm, ht, j, s => by
    dsimp only [appendRippleStages] at s ⊢
    refine lines_wires_ne_of_appendFullAdderStage _ _ _ _ ht
      (fun h => lines_wires_ne_sum_appendRippleStages p k aWire bWire o m (Nat.le_of_succ_le hm) h)
      (fun h => by cases aWire ⟨m, hm⟩ with | input _ => intro e; cases e | gate u =>
        intro e
        have hu : u.val = g₀ + 5 * o.val + 3 :=
          congrArg (fun | .gate v => v.val | .input _ => 0) e
        omega)
      (fun h => by cases bWire ⟨m, hm⟩ with | input _ => intro e; cases e | gate u =>
        intro e
        have hu : u.val = g₀ + 5 * o.val + 3 :=
          congrArg (fun | .gate v => v.val | .input _ => 0) e
        omega)
      (fun h e => by
        have hval : g₀ + 5 * m = g₀ + 5 * o.val + 3 :=
          congrArg (fun | .gate v => v.val | .input _ => 0) e
        omega)
      (by change g₀ + 5 * o.val + 3 ≠ g₀ + 1 + 5 * m; omega)
      (by change g₀ + 5 * o.val + 3 ≠ g₀ + 1 + 5 * m + 1; omega)
      (by change g₀ + 5 * o.val + 3 ≠ g₀ + 1 + 5 * m + 3; omega) j s

/-! ### 1. Kolesnikov–Schneider `k`-Bit Ripple-Carry Adder Circuit -/

/-- Explicit `k`-bit Kolesnikov–Schneider 1-AND-gate ripple-carry adder circuit over
`fullSignature 2 Bool` (`5 * k + 1` gates, `k` binary AND gates): input `Fin.append a b`
evaluates to `rippleAdd a b`, with pairwise distinct terminal output wires. -/
@[expose] def rippleAddCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) (k + k) k where
  size := 0 + 1 + 5 * k
  program :=
    appendRippleStages (Program.empty.gate ⟨.con false, Fin.elim0⟩) k
      (fun j => .input (Fin.castAdd k j)) (fun j => .input (Fin.natAdd k j)) k le_rfl
  outputs j := .gate ⟨0 + 5 * j.val + 3, by omega⟩

/-- **Functional correctness of `rippleAddCircuit`**: evaluating `rippleAddCircuit k` on
`Fin.append a b` produces `ABY.rippleAdd a b`. -/
theorem eval_rippleAddCircuit (k : ℕ) (a b : BitString k) :
    (rippleAddCircuit k).eval (fullInterpretation (k := 2)) (Fin.append a b) = rippleAdd a b := by
  funext j
  have h0 : (Program.empty.gate ⟨.con false, Fin.elim0⟩ :
      Program (fullSignature 2 Bool) (k + k) 1).trace (fullInterpretation (k := 2))
      (Fin.append a b) (.gate ⟨0, by omega⟩) = false := rfl
  have hsum := trace_appendRippleStages_sum (Program.empty.gate ⟨.con false, Fin.elim0⟩) k
    (fun i => .input (Fin.castAdd k i)) (fun i => .input (Fin.natAdd k i))
    (Fin.append a b) h0 k le_rfl j
  have ha : (fun i : Fin k => (Program.empty.gate ⟨.con false, Fin.elim0⟩ :
      Program (fullSignature 2 Bool) (k + k) 1).trace (fullInterpretation (k := 2))
      (Fin.append a b) (widenWire (g := 0) (g' := 1) (by omega) (.input (Fin.castAdd k i)))) = a :=
    funext fun i => by simp only [widenWire, Program.trace_input, Fin.append_left]
  have hb : (fun i : Fin k => (Program.empty.gate ⟨.con false, Fin.elim0⟩ :
      Program (fullSignature 2 Bool) (k + k) 1).trace (fullInterpretation (k := 2))
      (Fin.append a b) (widenWire (g := 0) (g' := 1) (by omega) (.input (Fin.natAdd k i)))) = b :=
    funext fun i => by simp only [widenWire, Program.trace_input, Fin.append_right]
  rw [ha, hb] at hsum
  simpa only [Circuit.eval, rippleAddCircuit, zero_add, Function.comp_apply, Fin.eta] using hsum

/-- `rippleAddCircuit k` computes modular addition in `ZMod (2 ^ k)` under
`Cslib.BitString.equivZModPow2`. -/
theorem equivZModPow2_eval_rippleAddCircuit (k : ℕ) (a b : ZMod (2 ^ k)) :
    BitString.equivZModPow2 k
        ((rippleAddCircuit k).eval (fullInterpretation (k := 2))
          (Fin.append ((BitString.equivZModPow2 k).symm a)
            ((BitString.equivZModPow2 k).symm b))) =
      a + b := by
  rw [eval_rippleAddCircuit, equivZModPow2_rippleAdd, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The output wires of `rippleAddCircuit k` are pairwise distinct. -/
theorem injective_outputs_rippleAddCircuit (k : ℕ) :
    Function.Injective (rippleAddCircuit k).outputs := fun i j hij => by
  dsimp only [rippleAddCircuit] at hij
  have hval : 0 + 5 * i.val + 3 = 0 + 5 * j.val + 3 :=
    congrArg (fun | .gate v => v.val | .input _ => 0) hij
  exact Fin.ext (by omega)

/-- Every output wire of `rippleAddCircuit k` is terminal (never read by any gate). -/
theorem terminal_outputs_rippleAddCircuit (k : ℕ)
    (g : Fin (rippleAddCircuit k).size)
    (s : Fin ((rippleAddCircuit k).topology.arity g)) (o : Fin k) :
    (rippleAddCircuit k).topology.wires g s ≠ (rippleAddCircuit k).outputs o := by
  dsimp only [rippleAddCircuit, Circuit.topology] at g s ⊢
  exact lines_wires_ne_sum_appendRippleStages (Program.empty.gate ⟨.con false, Fin.elim0⟩) k
    (fun i => .input (Fin.castAdd k i)) (fun i => .input (Fin.natAdd k i)) o k le_rfl
    (by omega) g s

/-- `rippleAddCircuit k` uses exactly `k` binary AND gates (one per bit, matching
[KolesnikovSchneider2008]). -/
theorem andGateCount_rippleAddCircuit (k : ℕ) :
    andGateCount (rippleAddCircuit k).program = k := by
  rw [rippleAddCircuit, andGateCount_appendRippleStages]
  simp [andGateCount, isAndOp]

/-! ### 2. Garbled `Y2A` Decode-and-Add Circuit -/

/-- `m ≤ k` XOR gates decoding `p₀ j ⊕ c₁ j` from input `Fin.append (Fin.append p₀ r) c₁`. -/
@[expose] def xorPrefixProgram (k : ℕ) :
    (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) ((k + k) + k) m
  | 0, _ => .empty
  | m + 1, hm =>
    (xorPrefixProgram k m (Nat.le_of_succ_le hm)).gate
      ⟨.fn fun v => xor (v 0) (v 1),
        ![.input (Fin.castAdd k (Fin.castAdd k ⟨m, hm⟩)),
          .input (Fin.natAdd (k + k) ⟨m, hm⟩)]⟩

private theorem trace_xorPrefixProgram (k : ℕ) (p₀ r c₁ : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin m),
      (xorPrefixProgram k m hm).trace (fullInterpretation (k := 2))
          (Fin.append (Fin.append p₀ r) c₁) (.gate j) =
        (p₀ + c₁) ⟨j.val, by omega⟩
  | 0, _, j => j.elim0
  | m + 1, hm, j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [xorPrefixProgram, Program.trace_gate_last]
      simp only [fullInterpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Program.trace_input, Fin.append_left, Fin.append_right,
        Fin.val_last, Pi.add_apply]
      cases p₀ ⟨m, hm⟩ <;> cases c₁ ⟨m, hm⟩ <;> rfl
    · intro j'
      exact (Program.trace_gate_castSucc (xorPrefixProgram k m (Nat.le_of_succ_le hm)) _
        (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁) (.gate j')).trans
        (trace_xorPrefixProgram k p₀ r c₁ m (Nat.le_of_succ_le hm) j')

private theorem andGateCount_xorPrefixProgram (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k), andGateCount (xorPrefixProgram k m hm) = 0
  | 0, _ => rfl
  | m + 1, hm => by
    rw [xorPrefixProgram, andGateCount, Program.foldl_gate]
    have h0 : isAndOp (.fn fun v => xor (v 0) (v 1)) = false := by decide
    simpa [andGateCount, h0] using andGateCount_xorPrefixProgram k m (Nat.le_of_succ_le hm)

/-- Explicit `k`-bit decode-and-add circuit for garbled `Y2A` over `fullSignature 2 Bool`
(`6 * k + 1` gates, `k` binary AND gates): given `P₀`'s input `Fin.append p₀ r` (permutation bits
and mask bits) and `P₁`'s input `c₁` (active colour bits), computes `rippleAdd (p₀ + c₁) r`. -/
@[expose] def y2aAdderCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) ((k + k) + k) k where
  size := k + 1 + 5 * k
  program :=
    appendRippleStages ((xorPrefixProgram k k le_rfl).gate ⟨.con false, Fin.elim0⟩) k
      (fun j => .gate j) (fun j => .input (Fin.castAdd k (Fin.natAdd k j))) k le_rfl
  outputs j := .gate ⟨k + 5 * j.val + 3, by omega⟩

/-- **Functional correctness of `y2aAdderCircuit`**: evaluating `y2aAdderCircuit k` on
`Fin.append (Fin.append p₀ r) c₁` computes `rippleAdd (p₀ + c₁) r`. -/
theorem eval_y2aAdderCircuit (k : ℕ) (p₀ r c₁ : BitString k) :
    (y2aAdderCircuit k).eval (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁) =
      rippleAdd (p₀ + c₁) r := by
  funext j
  set base := (xorPrefixProgram k k le_rfl).gate ⟨.con false, Fin.elim0⟩
  have h0 : base.trace (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁)
      (.gate ⟨k, by omega⟩) = false := by
    change base.trace (fullInterpretation (k := 2)) (Fin.append (Fin.append p₀ r) c₁)
      (.gate (Fin.last k)) = false
    rw [Program.trace_gate_last]
    rfl
  have hsum := trace_appendRippleStages_sum base k
    (fun i => .gate i) (fun i => .input (Fin.castAdd k (Fin.natAdd k i)))
    (Fin.append (Fin.append p₀ r) c₁) h0 k le_rfl j
  have ha : (fun i : Fin k => base.trace (fullInterpretation (k := 2))
      (Fin.append (Fin.append p₀ r) c₁) (widenWire (by omega) (.gate i))) = p₀ + c₁ := by
    funext i
    simpa [base, widenWire] using
      (trace_widenWire_gate (xorPrefixProgram k k le_rfl) ⟨.con false, Fin.elim0⟩
        (Fin.append (Fin.append p₀ r) c₁) (.gate i)).trans
        (trace_xorPrefixProgram k p₀ r c₁ k le_rfl i)
  have hb : (fun i : Fin k => base.trace (fullInterpretation (k := 2))
      (Fin.append (Fin.append p₀ r) c₁)
      (widenWire (g := k) (g' := k + 1) (by omega)
        (.input (Fin.castAdd k (Fin.natAdd k i))))) = r := by
    funext i
    simp only [widenWire, Program.trace_input, Fin.append_left, Fin.append_right]
  rw [ha, hb] at hsum
  simpa only [Circuit.eval, y2aAdderCircuit, Function.comp_apply, Fin.eta] using hsum

/-- The output wires of `y2aAdderCircuit k` are pairwise distinct. -/
theorem injective_outputs_y2aAdderCircuit (k : ℕ) :
    Function.Injective (y2aAdderCircuit k).outputs := fun i j hij => by
  dsimp only [y2aAdderCircuit] at hij
  have hval : k + 5 * i.val + 3 = k + 5 * j.val + 3 :=
    congrArg (fun | .gate v => v.val | .input _ => 0) hij
  exact Fin.ext (by omega)

/-- Every output wire of `y2aAdderCircuit k` is terminal (never read by any gate). -/
theorem terminal_outputs_y2aAdderCircuit (k : ℕ)
    (g : Fin (y2aAdderCircuit k).size)
    (s : Fin ((y2aAdderCircuit k).topology.arity g)) (o : Fin k) :
    (y2aAdderCircuit k).topology.wires g s ≠ (y2aAdderCircuit k).outputs o := by
  dsimp only [y2aAdderCircuit, Circuit.topology] at g s ⊢
  exact lines_wires_ne_sum_appendRippleStages
    ((xorPrefixProgram k k le_rfl).gate ⟨.con false, Fin.elim0⟩) k
    (fun i => .gate i) (fun i => .input (Fin.castAdd k (Fin.natAdd k i))) o k le_rfl
    (by omega) g s

/-- `y2aAdderCircuit k` uses exactly `k` binary AND gates. -/
theorem andGateCount_y2aAdderCircuit (k : ℕ) :
    andGateCount (y2aAdderCircuit k).program = k := by
  rw [y2aAdderCircuit, andGateCount_appendRippleStages]
  have hbase : andGateCount ((xorPrefixProgram k k le_rfl).gate ⟨.con false, Fin.elim0⟩) = 0 := by
    rw [andGateCount, Program.foldl_gate]
    simpa [andGateCount, isAndOp] using andGateCount_xorPrefixProgram k k le_rfl
  omega

/-! ### 3. Concrete Non-Vacuity Witness -/

/- Concrete witness at `k = 4`: `(11 + 7) mod 16 = 2` directly executed gate-by-gate on
`rippleAddCircuit 4` (`21` gates, `4` AND gates) and `y2aAdderCircuit 4` (`25` gates, `4` AND
gates) with `p₀ = 0b1010`, `c₁ = 0b0001` (`x = 0b1011 = 11`), `r = 7`. -/
private example :
    let a : BitString 4 := ![true, true, false, true]
    let b : BitString 4 := ![true, true, true, false]
    let expected : BitString 4 := ![false, true, false, false]
    let p₀ : BitString 4 := ![false, true, false, true]
    let c₁ : BitString 4 := ![true, false, false, false]
    (rippleAddCircuit 4).size = 21 ∧
      andGateCount (rippleAddCircuit 4).program = 4 ∧
      (rippleAddCircuit 4).eval (fullInterpretation (k := 2)) (Fin.append a b) = expected ∧
      (y2aAdderCircuit 4).size = 25 ∧
      andGateCount (y2aAdderCircuit 4).program = 4 ∧
      (y2aAdderCircuit 4).eval (fullInterpretation (k := 2))
        (Fin.append (Fin.append p₀ b) c₁) = expected := by
  decide

end Cslib.Crypto.Protocols.MPC.ABY
