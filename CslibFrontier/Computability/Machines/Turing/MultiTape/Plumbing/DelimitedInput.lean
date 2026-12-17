/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix

/-!
# Exact-space virtual input-tape simulations for delimited words

Two input-tape transformers for binary multi-tape Turing machines (`MultiTapeNTM` and
`MultiTapeTM`) that simulate framed inputs directly on the read-only input tape without copying to
work tapes, preserving visited-cell workspace exactly (even for `O(1)` or `0` space) and
preserving time up to a constant factor:

* **Removing empty-suffix framing (`simDelimitedEmpty`):** simulates a machine expecting
  `delimit u` directly on `u` in exact 1-to-1 lockstep (identical time `T` and identical space
  `S`), using a 3-state finite phase tracking marker vs. data positions.
* **Simulating on a framed prefix (`simOnDelimitedPrefix`):** simulates a machine expecting `u` on
  `delimit u ++ v` for an arbitrary unread suffix `v` within time `4 * T + 2` and identical space
  `S`, treating the framing terminator `false` as the virtual right end-of-input.

This module also provides prefix invariance of closed saved-coin replay
(`Turing.MultiTapePTM.runClosedCoins_append_of_length_le`): when `coins.length ≤ x.length`,
appending an unread suffix `y` to `x` leaves `runClosedCoins coins` unchanged.

## Main definitions

* `Turing.DelimitPhase`, `Turing.MultiTapeNTM.simDelimitedEmpty`,
  `Turing.MultiTapeTM.simDelimitedEmpty`: lockstep virtual-`delimit` simulator.
* `Turing.PrefixSimState`, `Turing.MultiTapeNTM.simOnDelimitedPrefix`,
  `Turing.MultiTapeTM.simOnDelimitedPrefix`: exact-space framed-prefix simulator.
* `Turing.FirstBitAfterFrameState`, `Turing.firstBitAfterFrameTM`: zero-space first-bit reader
  past a delimited prefix.

## Main results

* `Turing.MultiTapeTM.simDelimitedEmpty_computesInTimeAndSpace`,
  `Turing.MultiTapeNTM.simDelimitedEmpty_decidesInTime`: exact time and space preservation for
  `simDelimitedEmpty`.
* `Turing.MultiTapeTM.simOnDelimitedPrefix_computesInTimeAndSpace`,
  `Turing.MultiTapeNTM.simOnDelimitedPrefix_decidesInTime`: `4 * T + 2` time and exact space
  preservation for `simOnDelimitedPrefix`.
* `Turing.MultiTapePTM.runClosedCoins_append_of_length_le`: suffix invariance of closed coin
  replay within `x.length` coins.
* `Turing.firstBitAfterFrameTM_computesInTimeAndSpace`: linear-time, zero-space first-bit reading
  after a delimited prefix.
-/

public section

namespace Turing

open MultiTapeTM

/-! ### 1. Indexing lemmas for `delimit` -/

private lemma getElem?_delimit_even (u : List Bool) {i : ℕ} (hi : i < u.length) :
    (delimit u)[2 * i]? = some true := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b u ih =>
    cases i with
    | zero => simp [delimit_cons]
    | succ i =>
      simp only [List.length_cons] at hi
      rw [delimit_cons, show 2 * (i + 1) = (2 * i + 1) + 1 by omega]
      simpa only [List.getElem?_cons_succ] using ih (by omega)

private lemma getElem?_delimit_odd (u : List Bool) {i : ℕ} (hi : i < u.length) :
    (delimit u)[2 * i + 1]? = some u[i] := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b u ih =>
    cases i with
    | zero => simp [delimit_cons]
    | succ i =>
      simp only [List.length_cons] at hi
      rw [delimit_cons, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]
      simpa only [List.getElem?_cons_succ, List.getElem_cons_succ] using ih (by omega)

private lemma getElem?_delimit_end (u : List Bool) :
    (delimit u)[2 * u.length]? = some false := by
  induction u with
  | nil => simp [delimit_nil]
  | cons b u ih =>
    rw [delimit_cons, List.length_cons, show 2 * (u.length + 1) = 2 * u.length + 2 by omega]
    simpa only [List.getElem?_cons_succ] using ih

/-! ### 2. Lockstep simulation of `delimit u` over `u` -/

/-- Finite input-head phase for simulating a machine on `delimit u` directly on `u`:
`marker` sits at odd positions `2 * p - 1`, `dataOrLeft` at even positions `2 * p`, and
`rightEnd` at the right blank `2 * |u| + 2`. -/
inductive DelimitPhase
  /-- Positioned at a framing marker (`true` before a data bit, or final `false`). -/
  | marker
  /-- Positioned at a data bit or the left input boundary (`pos = 0`). -/
  | dataOrLeft
  /-- Positioned at the right input boundary beyond the final `false`. -/
  | rightEnd
  deriving DecidableEq

instance : Finite DelimitPhase :=
  Finite.of_injective
    (fun p => match p with | .marker => (0 : Fin 3) | .dataOrLeft => 1 | .rightEnd => 2)
    (fun a b h => by cases a <;> cases b <;> simp_all)

private def delimitVirtualSym (ph : DelimitPhase) (inp : Option Bool) : Option Bool :=
  match ph, inp with
  | .marker, some _ => some true
  | .marker, none => some false
  | .dataOrLeft, b => b
  | .rightEnd, _ => none

private def delimitNextPhase (ph : DelimitPhase) (inp : Option Bool) (dir : SignType) :
    DelimitPhase × SignType :=
  match ph, inp, dir with
  | .marker, some _, 0 => (.marker, 0)
  | .marker, some _, 1 => (.dataOrLeft, 0)
  | .marker, some _, -1 => (.dataOrLeft, -1)
  | .marker, none, 0 => (.marker, 0)
  | .marker, none, 1 => (.rightEnd, 0)
  | .marker, none, -1 => (.dataOrLeft, -1)
  | .dataOrLeft, none, 1 => (.marker, 1)
  | .dataOrLeft, none, _ => (.dataOrLeft, 0)
  | .dataOrLeft, some _, 0 => (.dataOrLeft, 0)
  | .dataOrLeft, some _, -1 => (.marker, 0)
  | .dataOrLeft, some _, 1 => (.marker, 1)
  | .rightEnd, _, -1 => (.marker, 0)
  | .rightEnd, _, _ => (.rightEnd, 0)

private def delimitAdaptAction {k : ℕ} {State : Type*} (ph : DelimitPhase) (inp : Option Bool)
    (a : Action k Bool State) : Action k Bool (State × DelimitPhase) :=
  let (ph', dir') := delimitNextPhase ph inp a.inputTape
  { inputTape := dir'
    workTapes := a.workTapes
    output := a.output
    state := a.state.map (·, ph') }

/-- Lockstep nondeterministic simulator running `ntm` on virtual input `delimit u` when given
physical input `u`, with identical work tapes, time, and space. -/
def MultiTapeNTM.simDelimitedEmpty {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State) :
    MultiTapeNTM k Bool (State × DelimitPhase) where
  q₀ := (ntm.q₀, .marker)
  Tr qp inp work a' :=
    ∃ a, ntm.Tr qp.1 (delimitVirtualSym qp.2 inp) work a ∧
      a' = delimitAdaptAction qp.2 inp a

private lemma simDelimitedEmpty_isDeterministic {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) :
    tm.toMultiTapeNTM.simDelimitedEmpty.IsDeterministic := by
  intro ⟨q, ph⟩ inp work
  refine ⟨delimitAdaptAction ph inp (tm.tr q (delimitVirtualSym ph inp) work),
    ⟨tm.tr q (delimitVirtualSym ph inp) work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
  rintro a' ⟨a, ha, rfl⟩
  rw [tm.tr_iff.mp ha]

/-- Lockstep deterministic simulator running `tm` on virtual input `delimit u` when given physical
input `u`, with identical work tapes, time, and space. -/
def MultiTapeTM.simDelimitedEmpty {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State) :
    MultiTapeTM k Bool (State × DelimitPhase) :=
  ⟨tm.toMultiTapeNTM.simDelimitedEmpty, simDelimitedEmpty_isDeterministic tm⟩

private def delimitVirtualPos (n : ℕ) (p : Fin (n + 2)) (ph : DelimitPhase) : ℕ :=
  match ph with
  | .marker => 2 * p.val - 1
  | .dataOrLeft => 2 * p.val
  | .rightEnd => 2 * n + 2

private structure DelimitMatch {k : ℕ} {State : Type*} {u : List Bool}
    (c : Cfg k Bool (State × DelimitPhase) u) (d : Cfg k Bool State (delimit u)) : Prop where
  workTapes : c.workTapes = d.workTapes
  workTapePos : c.workTapePos = d.workTapePos
  output : c.output = d.output
  ctrl : match c.state with
    | none => d.state = none
    | some (q, ph) =>
        d.state = some q ∧ d.inputPos.val = delimitVirtualPos u.length c.inputPos ph ∧
        (ph = .marker → 1 ≤ c.inputPos.val) ∧
        (ph = .dataOrLeft → c.inputPos.val ≤ u.length) ∧
        (ph = .rightEnd → c.inputPos.val = u.length + 1)

private lemma delimitMatch_halted_iff {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    (hm : DelimitMatch c d) : c.Halted ↔ d.Halted := by
  have h := hm.ctrl
  cases hc : c.state with
  | none =>
    rw [hc] at h
    simp [Cfg.Halted, hc, h]
  | some qp =>
    rw [hc] at h
    simp [Cfg.Halted, hc, h.1]

private lemma delimitMatch_inputSymbol {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    {q : State} {ph : DelimitPhase} (hm : DelimitMatch c d) (hc : c.state = some (q, ph)) :
    delimitVirtualSym ph c.inputSymbol = d.inputSymbol := by
  have hctrl := hm.ctrl
  rw [hc] at hctrl
  obtain ⟨-, hpos, h1, h2, h3⟩ := hctrl
  rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hpos]
  cases ph with
  | marker =>
    have hp1 : 1 ≤ c.inputPos.val := h1 rfl
    have hlt := c.inputPos.isLt
    by_cases hle : c.inputPos.val ≤ u.length
    · have hi : c.inputPos.val - 1 < u.length := by omega
      have hsym : inputAt u c.inputPos.val = some u[c.inputPos.val - 1] := by
        simp [inputAt, show c.inputPos.val ≠ 0 by omega, hi]
      rw [hsym, delimitVirtualSym, delimitVirtualPos, inputAt]
      simp only [show 2 * c.inputPos.val - 1 ≠ 0 by omega, ↓reduceIte,
        show 2 * c.inputPos.val - 1 - 1 = 2 * (c.inputPos.val - 1) by omega,
        getElem?_delimit_even u hi]
    · have heq : c.inputPos.val = u.length + 1 := by omega
      have hnone : u[u.length]? = none := List.getElem?_eq_none le_rfl
      rw [delimitVirtualPos, heq, inputAt, inputAt]
      simp only [show u.length + 1 ≠ 0 by omega, show 2 * (u.length + 1) - 1 ≠ 0 by omega,
        ↓reduceIte, Nat.add_sub_cancel, hnone, delimitVirtualSym,
        show 2 * (u.length + 1) - 1 - 1 = 2 * u.length by omega, getElem?_delimit_end u]
  | dataOrLeft =>
    have hle : c.inputPos.val ≤ u.length := h2 rfl
    cases hval : c.inputPos.val with
    | zero => simp [inputAt, delimitVirtualSym, delimitVirtualPos, hval]
    | succ i =>
      have hi : i < u.length := by omega
      rw [delimitVirtualSym, delimitVirtualPos, hval, inputAt, inputAt]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show 2 * (i + 1) ≠ 0 by omega,
        show i + 1 - 1 = i by omega, show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
        List.getElem?_eq_getElem hi, getElem?_delimit_odd u hi]
  | rightEnd =>
    have hnone : (delimit u)[2 * u.length + 1]? = none :=
      List.getElem?_eq_none (by rw [length_delimit])
    rw [delimitVirtualSym, delimitVirtualPos, inputAt]
    simp only [show 2 * u.length + 2 ≠ 0 by omega, ↓reduceIte,
      show 2 * u.length + 2 - 1 = 2 * u.length + 1 by omega, hnone]

private lemma delimitMatch_apply_pos_marker {u : List Bool} {p : Fin (u.length + 2)}
    {dpos : Fin ((delimit u).length + 2)} (hpos : dpos.val = 2 * p.val - 1)
    (hp1 : 1 ≤ p.val) (dir : SignType) :
    let (ph', dir') := delimitNextPhase .marker (inputAt u p.val) dir
    (moveInputPos dpos dir).val = delimitVirtualPos u.length (moveInputPos p dir') ph' ∧
    (ph' = .marker → 1 ≤ (moveInputPos p dir').val) ∧
    (ph' = .dataOrLeft → (moveInputPos p dir').val ≤ u.length) ∧
    (ph' = .rightEnd → (moveInputPos p dir').val = u.length + 1) := by
  have hplt := p.isLt
  have hlen : (delimit u).length = 2 * u.length + 1 := length_delimit u
  dsimp only
  by_cases hle : p.val ≤ u.length
  · have hinp : inputAt u p.val = some u[p.val - 1] := by
      simp [inputAt, show p.val ≠ 0 by omega, show p.val - 1 < u.length by omega]
    cases dir <;>
      simp only [hinp, delimitNextPhase, delimitVirtualPos, val_moveInputPos_eq_moveInputPosNat,
        moveInputPosNat, hpos, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        reduceCtorEq, false_implies, forall_const, true_and, and_true] <;>
      omega
  · have heq : p.val = u.length + 1 := by omega
    have hnone : u[u.length]? = none := List.getElem?_eq_none le_rfl
    have hinp : inputAt u p.val = none := by
      rw [heq, inputAt]
      simp only [show u.length + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel, hnone]
    rw [hinp]
    cases dir <;>
      simp only [delimitNextPhase, delimitVirtualPos, val_moveInputPos_eq_moveInputPosNat,
        moveInputPosNat, hpos, hlen, heq, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        reduceCtorEq, false_implies, forall_const, true_and, and_true] <;>
      omega

private lemma delimitMatch_apply_pos {u : List Bool} {p : Fin (u.length + 2)}
    {dpos : Fin ((delimit u).length + 2)} {ph : DelimitPhase}
    (hpos : dpos.val = delimitVirtualPos u.length p ph)
    (h1 : ph = .marker → 1 ≤ p.val) (h2 : ph = .dataOrLeft → p.val ≤ u.length)
    (h3 : ph = .rightEnd → p.val = u.length + 1) (dir : SignType) :
    let (ph', dir') := delimitNextPhase ph (inputAt u p.val) dir
    (moveInputPos dpos dir).val = delimitVirtualPos u.length (moveInputPos p dir') ph' ∧
    (ph' = .marker → 1 ≤ (moveInputPos p dir').val) ∧
    (ph' = .dataOrLeft → (moveInputPos p dir').val ≤ u.length) ∧
    (ph' = .rightEnd → (moveInputPos p dir').val = u.length + 1) := by
  have hplt := p.isLt
  have hlen : (delimit u).length = 2 * u.length + 1 := length_delimit u
  dsimp only
  cases ph with
  | marker => exact delimitMatch_apply_pos_marker hpos (h1 rfl) dir
  | dataOrLeft =>
    have hle := h2 rfl
    by_cases h0 : p.val = 0
    · have hinp : inputAt u p.val = none := by simp [inputAt, h0]
      rw [hinp]
      cases dir <;>
        simp only [delimitNextPhase, delimitVirtualPos, val_moveInputPos_eq_moveInputPosNat,
          moveInputPosNat, hpos, hlen, h0, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
          SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
          reduceCtorEq, false_implies, forall_const, true_and, and_true] <;>
        omega
    · have hinp : inputAt u p.val = some u[p.val - 1] := by
        simp [inputAt, h0, show p.val - 1 < u.length by omega]
      cases dir <;>
        simp only [hinp, delimitNextPhase, delimitVirtualPos, val_moveInputPos_eq_moveInputPosNat,
          moveInputPosNat, hpos, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
          SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
          reduceCtorEq, false_implies, forall_const, true_and, and_true] <;>
        omega
  | rightEnd =>
    have heq := h3 rfl
    cases dir <;>
      simp only [delimitNextPhase, delimitVirtualPos, val_moveInputPos_eq_moveInputPosNat,
        moveInputPosNat, hpos, hlen, heq, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        reduceCtorEq, false_implies, forall_const, true_and, and_true] <;>
      omega

private lemma delimitMatch_apply {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    {q : State} {ph : DelimitPhase} (hm : DelimitMatch c d) (hc : c.state = some (q, ph))
    (a : Action k Bool State) :
    DelimitMatch ((delimitAdaptAction ph c.inputSymbol a).apply c) (a.apply d) := by
  have hctrl := hm.ctrl
  rw [hc] at hctrl
  obtain ⟨-, hpos, h1, h2, h3⟩ := hctrl
  refine ⟨by simp [Action.apply, delimitAdaptAction, hm.workTapes, hm.workTapePos],
    by simp [Action.apply, delimitAdaptAction, hm.workTapePos],
    by simp [Action.apply, delimitAdaptAction, hm.output], ?_⟩
  cases ha : a.state with
  | none => simp [Action.apply, delimitAdaptAction, ha]
  | some q' =>
    have hstep := delimitMatch_apply_pos hpos h1 h2 h3 a.inputTape
    rw [← Cfg.inputSymbol_eq_inputAt] at hstep
    simpa only [Action.apply, delimitAdaptAction, ha, Option.map_some, true_and] using hstep

private lemma delimitMatch_step_fwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c c' : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    (hm : DelimitMatch c d) (hstep : ntm.simDelimitedEmpty.Step c c') :
    ∃ d', ntm.Step d d' ∧ DelimitMatch c' d' := by
  cases hc : c.state with
  | none =>
    have hd : d.state = none := by simpa [hc] using hm.ctrl
    rw [MultiTapeNTM.step_of_halt hc] at hstep
    exact ⟨d, (MultiTapeNTM.step_of_halt hd).mpr rfl, hstep ▸ hm⟩
  | some qp =>
    rcases qp with ⟨q, ph⟩
    have hd : d.state = some q := (by simpa [hc] using hm.ctrl : _ ∧ _).1
    simp only [MultiTapeNTM.Step, hc, MultiTapeNTM.simDelimitedEmpty] at hstep
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hstep
    have hws : c.workTapeSymbols = d.workTapeSymbols :=
      funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
    rw [delimitMatch_inputSymbol hm hc, hws] at ha
    refine ⟨a.apply d, ?_, delimitMatch_apply hm hc a⟩
    simp only [MultiTapeNTM.Step, hd]
    exact ⟨a, ha, rfl⟩

private lemma delimitMatch_step_bwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c : Cfg k Bool (State × DelimitPhase) u} {d d' : Cfg k Bool State (delimit u)}
    (hm : DelimitMatch c d) (hstep : ntm.Step d d') :
    ∃ c', ntm.simDelimitedEmpty.Step c c' ∧ DelimitMatch c' d' := by
  cases hc : c.state with
  | none =>
    have hd : d.state = none := by simpa [hc] using hm.ctrl
    rw [MultiTapeNTM.step_of_halt hd] at hstep
    exact ⟨c, (MultiTapeNTM.step_of_halt hc).mpr rfl, hstep ▸ hm⟩
  | some qp =>
    rcases qp with ⟨q, ph⟩
    have hd : d.state = some q := (by simpa [hc] using hm.ctrl : _ ∧ _).1
    simp only [MultiTapeNTM.Step, hd] at hstep
    obtain ⟨a, ha, rfl⟩ := hstep
    have hws : c.workTapeSymbols = d.workTapeSymbols :=
      funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
    rw [← delimitMatch_inputSymbol hm hc, ← hws] at ha
    refine ⟨(delimitAdaptAction ph c.inputSymbol a).apply c, ?_, delimitMatch_apply hm hc a⟩
    simp only [MultiTapeNTM.Step, hc, MultiTapeNTM.simDelimitedEmpty]
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

private lemma delimitMatch_init {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State)
    (u : List Bool) :
    DelimitMatch (ntm.simDelimitedEmpty.initCfg u) (ntm.initCfg (delimit u)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [MultiTapeNTM.initCfg, MultiTapeNTM.simDelimitedEmpty, Cfg.init, delimitVirtualPos]

private lemma exists_compPath_delimit_fwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State} (p : ntm.simDelimitedEmpty.ComputationPath u) :
    ∃ q : ntm.ComputationPath (delimit u),
      q.time = p.time ∧ DelimitMatch p.last q.last ∧
      MultiTapeNTM.RunPath.space p.toRunPath ≤ MultiTapeNTM.RunPath.space q.toRunPath := by
  suffices h : ∀ (r : ntm.simDelimitedEmpty.RunPath u) (d₀ : Cfg k Bool State (delimit u)),
      DelimitMatch r.head d₀ → ∃ q : ntm.RunPath (delimit u),
        q.head = d₀ ∧ q.length = r.length ∧ DelimitMatch r.last q.last ∧
        ∀ c ∈ r, ∃ d ∈ q, c.workTapePos = d.workTapePos by
    obtain ⟨q, hhead, hlen, hlast, hpos⟩ :=
      h p.toRunPath _ (p.head_eq.symm ▸ delimitMatch_init ntm u)
    refine ⟨⟨q, hhead⟩, hlen, hlast,
      MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath
        (S := MultiTapeNTM.RunPath.visitedByTapeHead q) fun c hc i => ?_⟩
    obtain ⟨d, hd, hwp⟩ := hpos c hc
    exact (MultiTapeNTM.RunPath.mem_visitedByTapeHead q).mpr ⟨d, hd, congrFun hwp.symm i⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    intro d₀ h₀
    refine ⟨RelSeries.singleton _ d₀, rfl, rfl, h₀, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨d₀, ⟨0, rfl⟩, h₀.workTapePos⟩
  | snoc r c hstep ih =>
    intro d₀ h₀
    obtain ⟨q, hhead, hlen, hlast, hpos⟩ := ih d₀ h₀
    obtain ⟨d', hdstep, hmatch'⟩ := delimitMatch_step_fwd hlast hstep
    refine ⟨q.snoc d' hdstep, by simpa using hhead, by simp [hlen], by simpa using hmatch',
      fun x hx => ?_⟩
    rcases RelSeries.mem_snoc.mp hx with hx | rfl
    · obtain ⟨d, hd, hwp⟩ := hpos x hx
      exact ⟨d, RelSeries.mem_snoc.mpr (Or.inl hd), hwp⟩
    · exact ⟨d', RelSeries.mem_snoc.mpr (Or.inr rfl), hmatch'.workTapePos⟩

private lemma exists_compPath_delimit_bwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State} (q : ntm.ComputationPath (delimit u)) :
    ∃ p : ntm.simDelimitedEmpty.ComputationPath u,
      p.time = q.time ∧ DelimitMatch p.last q.last := by
  suffices h : ∀ (r : ntm.RunPath (delimit u)) (c₀ : Cfg k Bool (State × DelimitPhase) u),
      DelimitMatch c₀ r.head → ∃ p : ntm.simDelimitedEmpty.RunPath u,
        p.head = c₀ ∧ p.length = r.length ∧ DelimitMatch p.last r.last by
    obtain ⟨p, hhead, hlen, hlast⟩ := h q.toRunPath _ (q.head_eq.symm ▸ delimitMatch_init ntm u)
    exact ⟨⟨p, hhead⟩, hlen, hlast⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton d =>
    intro c₀ h₀
    exact ⟨RelSeries.singleton _ c₀, rfl, rfl, h₀⟩
  | snoc r d hstep ih =>
    intro c₀ h₀
    obtain ⟨p, hhead, hlen, hlast⟩ := ih c₀ h₀
    obtain ⟨c', hcstep, hmatch'⟩ := delimitMatch_step_bwd hlast hstep
    exact ⟨p.snoc c' hcstep, by simpa using hhead, by simp [hlen], by simpa using hmatch'⟩

/-- `tm.simDelimitedEmpty` preserves exact time and exact space when simulating `delimit u` on
`u`. -/
theorem MultiTapeTM.simDelimitedEmpty_computesInTimeAndSpace {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) {u out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace (delimit u) out T S) :
    tm.simDelimitedEmpty.ComputesInTimeAndSpace u out T S := by
  have hrun : ∀ t, DelimitMatch (tm.simDelimitedEmpty.runFrom
      (tm.simDelimitedEmpty.initCfg u) t) (tm.runFrom (tm.initCfg (delimit u)) t) := by
    intro t
    induction t with
    | zero => exact delimitMatch_init tm.toMultiTapeNTM u
    | succ t ih =>
      rw [runFrom_succ, runFrom_succ]
      obtain ⟨d', hdstep, hmatch'⟩ :=
        delimitMatch_step_fwd ih (tm.simDelimitedEmpty.step_iff.mpr rfl)
      rw [← tm.step_iff.mp hdstep] at hmatch'
      exact hmatch'
  obtain ⟨⟨t, hhalt, hout⟩, htime, hspace⟩ := h
  refine ⟨⟨t, (delimitMatch_halted_iff (hrun t)).mpr hhalt, (hrun t).output.trans hout⟩,
    fun p hp => ?_, fun p => ?_⟩
  · obtain ⟨q, hqlen, hlast, -⟩ := exists_compPath_delimit_fwd p
    exact (delimitMatch_halted_iff hlast).mpr (htime q (hqlen.symm ▸ hp))
  · obtain ⟨q, -, -, hsp⟩ := exists_compPath_delimit_fwd p
    exact hsp.trans (hspace q)

/-- `ntm.simDelimitedEmpty` decides `{x | delimit (enc x) ∈ B}` in the exact same time bound as
`ntm` on `delimit (enc x)`. -/
theorem MultiTapeNTM.simDelimitedEmpty_decidesInTime {k : ℕ} {State : Type*} {α : Type*}
    {enc : α ↪ List Bool} {A : Set α} {t : α → ℕ} {ntm : MultiTapeNTM k Bool State}
    (h : ∀ x, ntm.RunsInTime (delimit (enc x)) (t x) ∧ (x ∈ A ↔ ntm.Accepts (delimit (enc x)))) :
    ntm.simDelimitedEmpty.DecidesInTime enc A t := by
  intro x
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hqlen, hlast, -⟩ := exists_compPath_delimit_fwd p
    exact (delimitMatch_halted_iff hlast).mpr ((h x).1 q (hqlen.symm ▸ hp))
  · rw [(h x).2]
    constructor
    · rintro ⟨q, hqhalt, hqout⟩
      obtain ⟨p, -, hlast⟩ := exists_compPath_delimit_bwd q
      exact ⟨p, (delimitMatch_halted_iff hlast).mpr hqhalt, hlast.output.trans hqout⟩
    · rintro ⟨p, hphalt, hpout⟩
      obtain ⟨q, -, hlast, -⟩ := exists_compPath_delimit_fwd p
      exact ⟨q, (delimitMatch_halted_iff hlast).mp hphalt, hlast.output.symm.trans hpout⟩

/-! ### 3. Exact-space simulation of `u` over `delimit u ++ v` -/

/-- Control state for simulating a machine expecting `u` directly on `delimit u ++ v` without
copying `u` to work tapes or reading `v`. -/
inductive PrefixSimState (State : Type*)
  /-- Aligned on a marker cell (`2 * pos - 1`) or the left blank (`0`). -/
  | ready (q : State)
  /-- Stepped onto the data cell (`2 * pos`) to read `u[pos - 1]`. -/
  | readData (q : State)
  /-- First left step when moving virtually left from a data cell. -/
  | stepLeft2 (q : State)
  /-- Final left step aligning back to `0` or `2 * pos - 1`. -/
  | moveLeft (q : State)
  deriving DecidableEq

instance {State : Type*} [Finite State] : Finite (PrefixSimState State) := by
  let _ := Fintype.ofFinite State
  exact Finite.of_injective
    (fun s => match s with
      | .ready q => ((0 : Fin 4), q)
      | .readData q => (1, q)
      | .stepLeft2 q => (2, q)
      | .moveLeft q => (3, q))
    (fun a b h => by cases a <;> cases b <;> simp_all)

private def prefixStayAction {k : ℕ} {State : Type*} (dir : SignType)
    (st : PrefixSimState State) : Action k Bool (PrefixSimState State) :=
  { inputTape := dir
    workTapes := fun _ => (none, 0)
    output := none
    state := some st }

private def prefixAdaptAtEnd {k : ℕ} {State : Type*} (isRight : Bool)
    (a : Action k Bool State) : Action k Bool (PrefixSimState State) :=
  if isRight then
    match a.inputTape, a.state with
    | -1, some q' =>
      { inputTape := -1, workTapes := a.workTapes, output := a.output
        state := some (.moveLeft q') }
    | _, st =>
      { inputTape := 0, workTapes := a.workTapes, output := a.output, state := st.map .ready }
  else
    { inputTape := match a.inputTape with | 1 => 1 | _ => 0
      workTapes := a.workTapes
      output := a.output
      state := a.state.map .ready }

private def prefixAdaptRead {k : ℕ} {State : Type*} (a : Action k Bool State) :
    Action k Bool (PrefixSimState State) :=
  match a.state with
  | none =>
    { inputTape := 0, workTapes := a.workTapes, output := a.output, state := none }
  | some q' =>
    match a.inputTape with
    | 1 =>
      { inputTape := 1, workTapes := a.workTapes, output := a.output, state := some (.ready q') }
    | 0 =>
      { inputTape := -1, workTapes := a.workTapes, output := a.output, state := some (.ready q') }
    | -1 =>
      { inputTape := -1, workTapes := a.workTapes, output := a.output
        state := some (.stepLeft2 q') }

/-- Exact-space nondeterministic simulator running `ntm` on virtual input `u` when given physical
input `delimit u ++ v` for an arbitrary unread suffix `v`. -/
def MultiTapeNTM.simOnDelimitedPrefix {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State) :
    MultiTapeNTM k Bool (PrefixSimState State) where
  q₀ := .ready ntm.q₀
  Tr s inp work a' :=
    match s with
    | .ready q =>
      match inp with
      | none => ∃ a, ntm.Tr q none work a ∧ a' = prefixAdaptAtEnd false a
      | some false => ∃ a, ntm.Tr q none work a ∧ a' = prefixAdaptAtEnd true a
      | some true => a' = prefixStayAction 1 (.readData q)
    | .readData q =>
      ∃ a, ntm.Tr q inp work a ∧ a' = prefixAdaptRead a
    | .stepLeft2 q => a' = prefixStayAction (-1) (.moveLeft q)
    | .moveLeft q =>
      match inp with
      | none => a' = prefixStayAction 0 (.ready q)
      | some _ => a' = prefixStayAction (-1) (.ready q)

private lemma simOnDelimitedPrefix_isDeterministic {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) :
    tm.toMultiTapeNTM.simOnDelimitedPrefix.IsDeterministic := by
  intro s inp work
  cases s with
  | ready q =>
    cases inp with
    | none =>
      refine ⟨prefixAdaptAtEnd false (tm.tr q none work),
        ⟨tm.tr q none work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      rw [tm.tr_iff.mp ha]
    | some b =>
      cases b
      · refine ⟨prefixAdaptAtEnd true (tm.tr q none work),
          ⟨tm.tr q none work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        rw [tm.tr_iff.mp ha]
      · exact ⟨prefixStayAction 1 (.readData q), rfl, fun _ h => h⟩
  | readData q =>
    refine ⟨prefixAdaptRead (tm.tr q inp work), ⟨tm.tr q inp work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [tm.tr_iff.mp ha]
  | stepLeft2 q => exact ⟨prefixStayAction (-1) (.moveLeft q), rfl, fun _ h => h⟩
  | moveLeft q =>
    cases inp with
    | none => exact ⟨prefixStayAction 0 (.ready q), rfl, fun _ h => h⟩
    | some _ => exact ⟨prefixStayAction (-1) (.ready q), rfl, fun _ h => h⟩

/-- Exact-space deterministic simulator running `tm` on virtual input `u` when given physical input
`delimit u ++ v` for an arbitrary unread suffix `v`. -/
def MultiTapeTM.simOnDelimitedPrefix {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State) :
    MultiTapeTM k Bool (PrefixSimState State) :=
  ⟨tm.toMultiTapeNTM.simOnDelimitedPrefix, simOnDelimitedPrefix_isDeterministic tm⟩

private def prefixPos (pos : ℕ) : ℕ :=
  if pos = 0 then 0 else 2 * pos - 1

private def prefixCredit {State : Type*} : Option (PrefixSimState State) → ℕ
  | none => 0
  | some (.ready _) => 1
  | some (.readData _) => 0
  | some (.stepLeft2 _) => 3
  | some (.moveLeft _) => 2

private structure PrefixMatch {k : ℕ} {State : Type*} {u v : List Bool}
    (c : Cfg k Bool State u)
    (c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)) : Prop where
  workTapes : c'.workTapes = c.workTapes
  workTapePos : c'.workTapePos = c.workTapePos
  output : c'.output = c.output
  ctrl : match c'.state with
    | none => c.state = none
    | some (.ready q) => c.state = some q ∧ c'.inputPos.val = prefixPos c.inputPos.val
    | some (.readData q) =>
        c.state = some q ∧ 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length ∧
        c'.inputPos.val = 2 * c.inputPos.val
    | some (.stepLeft2 q) =>
        c.state = some q ∧ c.inputPos.val < u.length ∧
        c'.inputPos.val = 2 * c.inputPos.val + 1
    | some (.moveLeft q) =>
        c.state = some q ∧ c.inputPos.val ≤ u.length ∧
        c'.inputPos.val = 2 * c.inputPos.val

private lemma prefixMatch_halted_iff {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') : c'.Halted ↔ c.Halted := by
  have h := hm.ctrl
  cases hc' : c'.state with
  | none =>
    rw [hc'] at h
    simp [Cfg.Halted, hc', h]
  | some s =>
    cases s <;>
    · rw [hc'] at h
      simp [Cfg.Halted, hc', h.1]

private lemma inputSymbol_delimit_append_at {k : ℕ} {State : Type*} {u v : List Bool}
    (c' : Cfg k Bool State (delimit u ++ v)) {p : ℕ} (hp : c'.inputPos.val = p) :
    (p = 0 → c'.inputSymbol = none) ∧
    (∀ i, (hi : i < u.length) → p = 2 * i + 1 → c'.inputSymbol = some true) ∧
    (∀ i, (hi : i < u.length) → p = 2 * i + 2 → c'.inputSymbol = some u[i]) ∧
    (p = 2 * u.length + 1 → c'.inputSymbol = some false) := by
  have hlen : (delimit u).length = 2 * u.length + 1 := length_delimit u
  rw [Cfg.inputSymbol_eq_inputAt, hp]
  refine ⟨fun h0 => by simp [inputAt, h0], fun i hi h2 => ?_, fun i hi h2 => ?_, fun h2 => ?_⟩
  · rw [inputAt]
    simp only [show p ≠ 0 by omega, ↓reduceIte, show p - 1 = 2 * i by omega]
    rw [List.getElem?_append_left (by omega), getElem?_delimit_even u hi]
  · rw [inputAt]
    simp only [show p ≠ 0 by omega, ↓reduceIte, show p - 1 = 2 * i + 1 by omega]
    rw [List.getElem?_append_left (by omega), getElem?_delimit_odd u hi]
  · rw [inputAt]
    simp only [show p ≠ 0 by omega, ↓reduceIte, show p - 1 = 2 * u.length by omega]
    rw [List.getElem?_append_left (by omega), getElem?_delimit_end u]

private lemma prefixMatch_apply_atEnd {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    {q : State} (hm : PrefixMatch c c') (hc' : c'.state = some (.ready q))
    (isRight : Bool) (hpos : if isRight then c.inputPos.val = u.length + 1 else c.inputPos.val = 0)
    (a : Action k Bool State) :
    PrefixMatch (a.apply c) ((prefixAdaptAtEnd isRight a).apply c') := by
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  have hcp := hctrl.2
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  rcases a with ⟨dir, wt, out, st⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases isRight <;> cases dir <;> cases st <;>
      simp [Action.apply, prefixAdaptAtEnd, hm.workTapes, hm.workTapePos]
  · cases isRight <;> cases dir <;> cases st <;>
      simp [Action.apply, prefixAdaptAtEnd, hm.workTapePos]
  · cases isRight <;> cases dir <;> cases st <;>
      simp [Action.apply, prefixAdaptAtEnd, hm.output]
  · cases isRight <;> cases st <;> cases dir <;>
      simp only [Bool.false_eq_true, ↓reduceIte, prefixAdaptAtEnd, Action.apply,
        Option.map_none, Option.map_some, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat,
        prefixPos, hcp, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        true_and] at hpos ⊢ <;>
      split_ifs <;> omega

private lemma prefixMatch_apply_read {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    {q : State} (hm : PrefixMatch c c') (hc' : c'.state = some (.readData q))
    (a : Action k Bool State) :
    PrefixMatch (a.apply c) ((prefixAdaptRead a).apply c') := by
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  obtain ⟨-, h1, hle, hcp⟩ := hctrl
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  rcases a with ⟨dir, wt, out, st⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases st <;> cases dir <;>
      simp [Action.apply, prefixAdaptRead, hm.workTapes, hm.workTapePos]
  · cases st <;> cases dir <;>
      simp [Action.apply, prefixAdaptRead, hm.workTapePos]
  · cases st <;> cases dir <;>
      simp [Action.apply, prefixAdaptRead, hm.output]
  · cases st <;> cases dir <;>
      simp only [prefixAdaptRead, Action.apply, val_moveInputPos_eq_moveInputPosNat,
        moveInputPosNat, prefixPos, hcp, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        true_and] <;>
      (try split_ifs) <;> omega

private lemma prefixMatch_step_fwd_ready {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c : Cfg k Bool State u} {q : State}
    {c' c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (hc' : c'.state = some (.ready q))
    (hstep : ntm.simOnDelimitedPrefix.Step c' c'') :
    (PrefixMatch c c'' ∧ prefixCredit c''.state + 1 = prefixCredit c'.state) ∨
    (∃ c₁, ntm.Step c c₁ ∧ PrefixMatch c₁ c'' ∧
      prefixCredit c''.state ≤ prefixCredit c'.state + 3) := by
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  obtain ⟨hc, hcp⟩ := hctrl
  have hws : c'.workTapeSymbols = c.workTapeSymbols :=
    funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
  simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix] at hstep
  have hsym := inputSymbol_delimit_append_at c' hcp
  by_cases h0 : c.inputPos.val = 0
  · have hs0 : c'.inputSymbol = none := hsym.1 (by simp [prefixPos, h0])
    rw [hs0] at hstep
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hstep
    have hcsym : c.inputSymbol = none := by simp [Cfg.inputSymbol_eq_inputAt, inputAt, h0]
    rw [← hcsym, hws] at ha
    refine Or.inr ⟨a.apply c, ?_, prefixMatch_apply_atEnd hm hc' false h0 a, ?_⟩
    · simp only [MultiTapeNTM.Step, hc]
      exact ⟨a, ha, rfl⟩
    · rcases a with ⟨dir, wt, out, st⟩
      cases st <;> simp [Action.apply, prefixAdaptAtEnd, prefixCredit, hc']
  · by_cases hle : c.inputPos.val ≤ u.length
    · have hs1 : c'.inputSymbol = some true :=
        hsym.2.1 (c.inputPos.val - 1) (by omega) (by
          simp only [prefixPos, h0, ↓reduceIte]
          omega)
      rw [hs1] at hstep
      obtain ⟨_, rfl, rfl⟩ := hstep
      refine Or.inl ⟨⟨by simp [Action.apply, prefixStayAction, hm.workTapes],
        by simp [Action.apply, prefixStayAction, hm.workTapePos],
        by simp [Action.apply, prefixStayAction, hm.output], ?_⟩, by simp [Action.apply,
          prefixStayAction, prefixCredit, hc']⟩
      simp only [Action.apply, prefixStayAction, hc, true_and,
        val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hcp, prefixPos,
        h0, ↓reduceIte, hlen, SignType.coe_one]
      omega
    · have heq : c.inputPos.val = u.length + 1 := by
        have := c.inputPos.isLt
        omega
      have hs2 : c'.inputSymbol = some false :=
        hsym.2.2.2 (by
          simp only [prefixPos, h0, ↓reduceIte]
          omega)
      rw [hs2] at hstep
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hstep
      have hcsym : c.inputSymbol = none := by
        rw [Cfg.inputSymbol_eq_inputAt, inputAt]
        simp only [show c.inputPos.val ≠ 0 by omega, ↓reduceIte]
        exact List.getElem?_eq_none (by omega)
      rw [← hcsym, hws] at ha
      refine Or.inr ⟨a.apply c, ?_, prefixMatch_apply_atEnd hm hc' true heq a, ?_⟩
      · simp only [MultiTapeNTM.Step, hc]
        exact ⟨a, ha, rfl⟩
      · rcases a with ⟨dir, wt, out, st⟩
        cases dir <;> cases st <;> simp [Action.apply, prefixAdaptAtEnd, prefixCredit, hc']

private lemma prefixMatch_step_fwd_moveLeft {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u} {q : State}
    {c' c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (hc' : c'.state = some (.moveLeft q))
    (hstep : ntm.simOnDelimitedPrefix.Step c' c'') :
    PrefixMatch c c'' ∧ prefixCredit c''.state + 1 = prefixCredit c'.state := by
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  obtain ⟨hc, hle, hcp⟩ := hctrl
  simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix] at hstep
  have hsym := inputSymbol_delimit_append_at c' hcp
  by_cases h0 : c.inputPos.val = 0
  · rw [hsym.1 (by omega)] at hstep
    obtain ⟨_, rfl, rfl⟩ := hstep
    refine ⟨⟨by simp [Action.apply, prefixStayAction, hm.workTapes],
      by simp [Action.apply, prefixStayAction, hm.workTapePos],
      by simp [Action.apply, prefixStayAction, hm.output], ?_⟩,
      by simp [Action.apply, prefixStayAction, prefixCredit, hc']⟩
    simp [Action.apply, prefixStayAction, hc, prefixPos, h0, hcp]
  · rw [hsym.2.2.1 (c.inputPos.val - 1) (by omega) (by omega)] at hstep
    obtain ⟨_, rfl, rfl⟩ := hstep
    refine ⟨⟨by simp [Action.apply, prefixStayAction, hm.workTapes],
      by simp [Action.apply, prefixStayAction, hm.workTapePos],
      by simp [Action.apply, prefixStayAction, hm.output], ?_⟩,
      by simp [Action.apply, prefixStayAction, prefixCredit, hc']⟩
    simp only [Action.apply, prefixStayAction, hc, true_and,
      val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hcp, prefixPos,
      h0, ↓reduceIte, hlen, SignType.coe_neg_one]
    omega

private lemma prefixMatch_step_fwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c : Cfg k Bool State u}
    {c' c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (hstep : ntm.simOnDelimitedPrefix.Step c' c'') :
    (PrefixMatch c c'' ∧ prefixCredit c''.state + 1 = prefixCredit c'.state) ∨
    (∃ c₁, ntm.Step c c₁ ∧ PrefixMatch c₁ c'' ∧
      prefixCredit c''.state ≤ prefixCredit c'.state + 3) := by
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  have hctrl := hm.ctrl
  cases hc' : c'.state with
  | none =>
    rw [hc'] at hctrl
    rw [MultiTapeNTM.step_of_halt hc'] at hstep
    subst hstep
    exact Or.inr ⟨c, (MultiTapeNTM.step_of_halt hctrl).mpr rfl, hm, by simp [hc']⟩
  | some s =>
    rw [hc'] at hctrl
    cases s with
    | ready q => simpa only [hc'] using prefixMatch_step_fwd_ready hm hc' hstep
    | readData q =>
      obtain ⟨hc, h1, hle, hcp⟩ := hctrl
      have hws : c'.workTapeSymbols = c.workTapeSymbols :=
        funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
      simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix] at hstep
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hstep
      have hs : c'.inputSymbol = some u[c.inputPos.val - 1] :=
        (inputSymbol_delimit_append_at c' hcp).2.2.1 (c.inputPos.val - 1) (by omega) (by omega)
      have hcsym : c.inputSymbol = some u[c.inputPos.val - 1] := by
        rw [Cfg.inputSymbol_eq_inputAt, inputAt]
        simp only [show c.inputPos.val ≠ 0 by omega, ↓reduceIte]
        exact List.getElem?_eq_getElem (by omega)
      rw [hs, ← hcsym, hws] at ha
      refine Or.inr ⟨a.apply c, ?_, prefixMatch_apply_read hm hc' a, ?_⟩
      · simp only [MultiTapeNTM.Step, hc]
        exact ⟨a, ha, rfl⟩
      · rcases a with ⟨dir, wt, out, st⟩
        cases st <;> cases dir <;> simp [Action.apply, prefixAdaptRead, prefixCredit]
    | stepLeft2 q =>
      obtain ⟨hc, hlt, hcp⟩ := hctrl
      simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix] at hstep
      obtain ⟨_, rfl, rfl⟩ := hstep
      refine Or.inl ⟨⟨by simp [Action.apply, prefixStayAction, hm.workTapes],
        by simp [Action.apply, prefixStayAction, hm.workTapePos],
        by simp [Action.apply, prefixStayAction, hm.output], ?_⟩,
        by simp [Action.apply, prefixStayAction, prefixCredit]⟩
      simp only [Action.apply, prefixStayAction, hc, true_and,
        val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hcp, hlen, SignType.coe_neg_one]
      omega
    | moveLeft q =>
      exact Or.inl (by simpa only [hc'] using prefixMatch_step_fwd_moveLeft hm hc' hstep)

private lemma prefixMatch_finish_moveLeft {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c₁ : Cfg k Bool State u}
    {e' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)} {q : State}
    (he : PrefixMatch c₁ e') (hst : e'.state = some (.moveLeft q)) :
    ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
      r.head = e' ∧ PrefixMatch c₁ r.last ∧ r.last.state = c₁.state.map .ready := by
  have hctrl := he.ctrl
  rw [hst] at hctrl
  have hact : ∃ a', ntm.simOnDelimitedPrefix.Tr (.moveLeft q) e'.inputSymbol e'.workTapeSymbols a' ∧
      a'.state = some (.ready q) := by
    cases e'.inputSymbol with
    | none => exact ⟨prefixStayAction 0 (.ready q), rfl, rfl⟩
    | some _ => exact ⟨prefixStayAction (-1) (.ready q), rfl, rfl⟩
  obtain ⟨a', ha', ha'st⟩ := hact
  have hs : ntm.simOnDelimitedPrefix.Step e' (a'.apply e') := by
    simp only [MultiTapeNTM.Step, hst]
    exact ⟨a', ha', rfl⟩
  have hm' := (prefixMatch_step_fwd_moveLeft he hst hs).1
  refine ⟨(RelSeries.singleton _ e').snoc (a'.apply e') hs, rfl, hm', ?_⟩
  simp only [RelSeries.last_snoc, Action.apply, ha'st, hctrl.1, Option.map_some]

private lemma prefixMatch_finish_stepLeft2 {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c₁ : Cfg k Bool State u}
    {d' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)} {q : State}
    (hd : PrefixMatch c₁ d') (hst : d'.state = some (.stepLeft2 q)) :
    ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
      r.head = d' ∧ PrefixMatch c₁ r.last ∧ r.last.state = c₁.state.map .ready := by
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  have hctrl := hd.ctrl
  rw [hst] at hctrl
  obtain ⟨hc₁, hlt, hcp⟩ := hctrl
  let e' := (prefixStayAction (-1) (.moveLeft q)).apply d'
  have hs : ntm.simOnDelimitedPrefix.Step d' e' := by
    simp only [MultiTapeNTM.Step, hst]
    exact ⟨_, rfl, rfl⟩
  have hm1 : PrefixMatch c₁ e' := by
    refine ⟨by simp [e', Action.apply, prefixStayAction, hd.workTapes],
      by simp [e', Action.apply, prefixStayAction, hd.workTapePos],
      by simp [e', Action.apply, prefixStayAction, hd.output], ?_⟩
    simp only [e', Action.apply, prefixStayAction, hc₁, true_and,
      val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hcp, hlen, SignType.coe_neg_one]
    omega
  obtain ⟨r, hrhead, hrmatch, hrst⟩ := prefixMatch_finish_moveLeft (ntm := ntm) hm1 rfl
  let r0 : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v) :=
    (RelSeries.singleton _ d').snoc e' hs
  exact ⟨r0.smash r (by
      simp only [r0]
      exact hrhead.symm), rfl,
    by simpa using hrmatch, by simpa using hrst⟩

private lemma prefixMatch_step_bwd_inner {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)} {q : State}
    (hm : PrefixMatch c c') (hc : c.state = some q) (hready : c'.state = some (.ready q))
    (h0 : c.inputPos.val ≠ 0) (hle : c.inputPos.val ≤ u.length)
    {a : Action k Bool State} (ha : ntm.Tr q c.inputSymbol c.workTapeSymbols a) :
    ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
      r.head = c' ∧ PrefixMatch (a.apply c) r.last ∧
      r.last.state = (a.apply c).state.map .ready := by
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  have hctrl := hm.ctrl
  rw [hready] at hctrl
  have hcp := hctrl.2
  have hs1 : c'.inputSymbol = some true :=
    (inputSymbol_delimit_append_at c' hcp).2.1 (c.inputPos.val - 1) (by omega) (by
      simp only [prefixPos, h0, ↓reduceIte]
      omega)
  let d1 := (prefixStayAction 1 (.readData q)).apply c'
  have hst1 : ntm.simOnDelimitedPrefix.Step c' d1 := by
    simp only [MultiTapeNTM.Step, hready, MultiTapeNTM.simOnDelimitedPrefix, hs1]
    exact ⟨_, rfl, rfl⟩
  have hm1 : PrefixMatch c d1 := by
    refine ⟨by simp [d1, Action.apply, prefixStayAction, hm.workTapes],
      by simp [d1, Action.apply, prefixStayAction, hm.workTapePos],
      by simp [d1, Action.apply, prefixStayAction, hm.output], ?_⟩
    simp only [d1, Action.apply, prefixStayAction, hc, true_and,
      val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hcp, prefixPos,
      h0, ↓reduceIte, hlen, SignType.coe_one]
    omega
  have hctrl1 := hm1.ctrl
  simp only [d1, Action.apply, prefixStayAction] at hctrl1
  have hcsym : c.inputSymbol = some u[c.inputPos.val - 1] := by
    rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    simp only [h0, ↓reduceIte]
    exact List.getElem?_eq_getElem (by omega)
  have hs2 : d1.inputSymbol = some u[c.inputPos.val - 1] :=
    (inputSymbol_delimit_append_at d1 hctrl1.2.2.2).2.2.1 (c.inputPos.val - 1) (by omega) (by omega)
  have hws : d1.workTapeSymbols = c.workTapeSymbols :=
    funext fun _ => by simp only [Cfg.workTapeSymbols, hm1.workTapes, hm1.workTapePos]
  rw [hcsym, ← hs2, ← hws] at ha
  let d2 := (prefixAdaptRead a).apply d1
  have hst2 : ntm.simOnDelimitedPrefix.Step d1 d2 := by
    simp only [MultiTapeNTM.Step, d1, Action.apply, prefixStayAction,
      MultiTapeNTM.simOnDelimitedPrefix]
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hm2 : PrefixMatch (a.apply c) d2 := prefixMatch_apply_read hm1 rfl a
  let r1 : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v) :=
    (RelSeries.singleton _ c').snoc d1 hst1
  let r0 : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v) :=
    r1.snoc d2 (by
      simp only [r1]
      exact hst2)
  cases ha_st : a.state with
  | none =>
    exact ⟨r0, rfl, hm2, by simp [r0, d2, Action.apply, prefixAdaptRead, ha_st]⟩
  | some q' =>
    cases ha_dir : a.inputTape with
    | neg =>
      obtain ⟨r2, hr2h, hr2m, hr2s⟩ := prefixMatch_finish_stepLeft2 (ntm := ntm) (q := q') hm2
        (by simp [d2, Action.apply, prefixAdaptRead, ha_st, ha_dir])
      exact ⟨r0.smash r2 (by
          simp only [r0, RelSeries.last_snoc]
          exact hr2h.symm), rfl,
        by simpa using hr2m, by simpa using hr2s⟩
    | zero => exact ⟨r0, rfl, hm2, by simp [r0, d2, Action.apply, prefixAdaptRead, ha_st, ha_dir]⟩
    | pos => exact ⟨r0, rfl, hm2, by simp [r0, d2, Action.apply, prefixAdaptRead, ha_st, ha_dir]⟩

private lemma prefixMatch_step_bwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c c₁ : Cfg k Bool State u}
    {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (hready : c'.state = c.state.map .ready) (hstep : ntm.Step c c₁) :
    ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
      r.head = c' ∧ PrefixMatch c₁ r.last ∧ r.last.state = c₁.state.map .ready := by
  cases hc : c.state with
  | none =>
    rw [hc] at hready
    rw [MultiTapeNTM.step_of_halt hc] at hstep
    exact ⟨RelSeries.singleton _ c', rfl, hstep ▸ hm, by simpa [hstep, hc] using hready⟩
  | some q =>
    rw [hc, Option.map_some] at hready
    have hctrl := hm.ctrl
    rw [hready] at hctrl
    simp only [MultiTapeNTM.Step, hc] at hstep
    obtain ⟨a, ha, rfl⟩ := hstep
    have hws : c'.workTapeSymbols = c.workTapeSymbols :=
      funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
    have hsym := inputSymbol_delimit_append_at c' hctrl.2
    by_cases h0 : c.inputPos.val = 0
    · have hcsym : c.inputSymbol = none := by simp [Cfg.inputSymbol_eq_inputAt, inputAt, h0]
      have hs0 : c'.inputSymbol = none := hsym.1 (by simp [prefixPos, h0])
      rw [hcsym, ← hws] at ha
      have hst : ntm.simOnDelimitedPrefix.Step c' ((prefixAdaptAtEnd false a).apply c') := by
        simp only [MultiTapeNTM.Step, hready, MultiTapeNTM.simOnDelimitedPrefix, hs0]
        exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨(RelSeries.singleton _ c').snoc _ hst, rfl,
        prefixMatch_apply_atEnd hm hready false h0 a, ?_⟩
      simp [Action.apply, prefixAdaptAtEnd]
    · by_cases hle : c.inputPos.val ≤ u.length
      · exact prefixMatch_step_bwd_inner hm hc hready h0 hle ha
      · have heq : c.inputPos.val = u.length + 1 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp c.inputPos.isLt) (Nat.lt_of_not_ge hle)
        have hcsym : c.inputSymbol = none := by
          rw [Cfg.inputSymbol_eq_inputAt, inputAt]
          simp only [h0, ↓reduceIte]
          exact List.getElem?_eq_none (by omega)
        have hs2 : c'.inputSymbol = some false :=
          hsym.2.2.2 (by
            simp only [prefixPos, h0, ↓reduceIte]
            omega)
        rw [hcsym, ← hws] at ha
        let d1 := (prefixAdaptAtEnd true a).apply c'
        have hst1 : ntm.simOnDelimitedPrefix.Step c' d1 := by
          simp only [MultiTapeNTM.Step, hready, MultiTapeNTM.simOnDelimitedPrefix, hs2]
          exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have hm1 : PrefixMatch (a.apply c) d1 := prefixMatch_apply_atEnd hm hready true heq a
        let r0 : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v) :=
          (RelSeries.singleton _ c').snoc d1 hst1
        cases ha_dir : a.inputTape with
        | neg =>
          cases ha_st : a.state with
          | some q' =>
            obtain ⟨r1, hr1h, hr1m, hr1s⟩ := prefixMatch_finish_moveLeft (ntm := ntm) (q := q') hm1
              (by simp [d1, Action.apply, prefixAdaptAtEnd, ha_dir, ha_st])
            exact ⟨r0.smash r1 (by
                simp only [r0]
                exact hr1h.symm), rfl,
              by simpa using hr1m, by simpa using hr1s⟩
          | none =>
            exact ⟨r0, rfl, hm1, by simp [r0, d1, Action.apply, prefixAdaptAtEnd, ha_dir, ha_st]⟩
        | zero | pos =>
          exact ⟨r0, rfl, hm1, by simp [r0, d1, Action.apply, prefixAdaptAtEnd, ha_dir]⟩

private lemma prefixMatch_init {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State)
    (u v : List Bool) :
    PrefixMatch (ntm.initCfg u) (ntm.simOnDelimitedPrefix.initCfg (delimit u ++ v)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [MultiTapeNTM.initCfg, MultiTapeNTM.simOnDelimitedPrefix, Cfg.init, prefixPos]

private lemma exists_compPath_prefix_fwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    (p' : ntm.simOnDelimitedPrefix.ComputationPath (delimit u ++ v)) :
    ∃ p : ntm.ComputationPath u,
      p'.time + prefixCredit p'.last.state ≤ 4 * p.time + 1 ∧
      PrefixMatch p.last p'.last ∧
      MultiTapeNTM.RunPath.space p'.toRunPath ≤ MultiTapeNTM.RunPath.space p.toRunPath := by
  suffices h : ∀ (r' : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v))
      (c₀ : Cfg k Bool State u), PrefixMatch c₀ r'.head →
      ∃ r : ntm.RunPath u, r.head = c₀ ∧
        r'.length + prefixCredit r'.last.state ≤ 4 * r.length + prefixCredit r'.head.state ∧
        PrefixMatch r.last r'.last ∧
        ∀ d' ∈ r', ∃ d ∈ r, d'.workTapePos = d.workTapePos by
    obtain ⟨r, hhead, hlen, hlast, hpos⟩ :=
      h p'.toRunPath _ (p'.head_eq.symm ▸ prefixMatch_init ntm u v)
    have hcr0 : prefixCredit p'.toRunPath.head.state = 1 := by
      rw [p'.head_eq]
      rfl
    refine ⟨⟨r, hhead⟩, hcr0 ▸ hlen, hlast,
      MultiTapeNTM.RunPath.space_le_sum_card p'.toRunPath
        (S := MultiTapeNTM.RunPath.visitedByTapeHead r) fun d' hd' i => ?_⟩
    obtain ⟨d, hd, hwp⟩ := hpos d' hd'
    exact (MultiTapeNTM.RunPath.mem_visitedByTapeHead r).mpr ⟨d, hd, congrFun hwp.symm i⟩
  intro r'
  induction r' using RelSeries.inductionOn' with
  | singleton d₀ =>
    intro c₀ h₀
    refine ⟨RelSeries.singleton _ c₀, rfl, by simp, h₀, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨c₀, ⟨0, rfl⟩, h₀.workTapePos⟩
  | snoc r' d' hstep ih =>
    intro c₀ h₀
    obtain ⟨r, hhead, hlen, hlast, hpos⟩ := ih c₀ h₀
    rcases prefixMatch_step_fwd hlast hstep with ⟨hm', hcr⟩ | ⟨c₁, hcstep, hm', hcr⟩
    · refine ⟨r, hhead, ?_, by simpa using hm', fun x hx => ?_⟩
      · simp only [RelSeries.snoc_length, RelSeries.head_snoc, RelSeries.last_snoc]
        omega
      · rcases RelSeries.mem_snoc.mp hx with hx | rfl
        · exact hpos x hx
        · exact ⟨r.last, RelSeries.last_mem r, hm'.workTapePos⟩
    · refine ⟨r.snoc c₁ hcstep, by simpa using hhead, ?_, by simpa using hm', fun x hx => ?_⟩
      · simp only [RelSeries.snoc_length, RelSeries.head_snoc, RelSeries.last_snoc]
        omega
      · rcases RelSeries.mem_snoc.mp hx with hx | rfl
        · obtain ⟨d, hd, hwp⟩ := hpos x hx
          exact ⟨d, RelSeries.mem_snoc.mpr (Or.inl hd), hwp⟩
        · exact ⟨c₁, RelSeries.mem_snoc.mpr (Or.inr rfl), hm'.workTapePos⟩

private lemma exists_compPath_prefix_bwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} (p : ntm.ComputationPath u) :
    ∃ p' : ntm.simOnDelimitedPrefix.ComputationPath (delimit u ++ v),
      PrefixMatch p.last p'.last ∧ p'.last.state = p.last.state.map .ready := by
  suffices h : ∀ (r : ntm.RunPath u) (c₀' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)),
      PrefixMatch r.head c₀' → c₀'.state = r.head.state.map .ready →
      ∃ r' : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
        r'.head = c₀' ∧ PrefixMatch r.last r'.last ∧ r'.last.state = r.last.state.map .ready by
    obtain ⟨r', hhead, hlast, hst⟩ :=
      h p.toRunPath _ (p.head_eq.symm ▸ prefixMatch_init ntm u v) (by
        rw [p.head_eq]
        rfl)
    exact ⟨⟨r', hhead⟩, hlast, hst⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    intro c₀' h₀ hst
    exact ⟨RelSeries.singleton _ c₀', rfl, h₀, hst⟩
  | snoc r c₁ hstep ih =>
    intro c₀' h₀ hst
    obtain ⟨r', hhead, hlast, hst'⟩ := ih c₀' h₀ hst
    obtain ⟨seg, hsegh, hsegm, hsegs⟩ := prefixMatch_step_bwd hlast hst' hstep
    exact ⟨r'.smash seg hsegh.symm, by simpa using hhead,
      by simpa using hsegm, by simpa using hsegs⟩

/-- `tm.simOnDelimitedPrefix` computes the same output on `delimit u ++ v` in time `4 * T + 2`
and exact space `S`, completely independent of the unread suffix `v`. -/
theorem MultiTapeTM.simOnDelimitedPrefix_computesInTimeAndSpace {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) {u v out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace u out T S) :
    tm.simOnDelimitedPrefix.ComputesInTimeAndSpace (delimit u ++ v) out (4 * T + 2) S := by
  obtain ⟨⟨t, hhalt, hout⟩, htime, hspace⟩ := h
  have htime' : tm.simOnDelimitedPrefix.RunsInTime (delimit u ++ v) (4 * T + 2) := by
    intro (p' : tm.toMultiTapeNTM.simOnDelimitedPrefix.ComputationPath (delimit u ++ v)) hp'
    change 4 * T + 2 ≤ p'.time at hp'
    obtain ⟨p, hlen, hlast, -⟩ := exists_compPath_prefix_fwd p'
    exact (prefixMatch_halted_iff hlast).mpr (htime p (by omega))
  have hspace' : tm.simOnDelimitedPrefix.RunsInSpace (delimit u ++ v) S := by
    intro p'
    obtain ⟨p, -, -, hsp⟩ := exists_compPath_prefix_fwd p'
    exact hsp.trans (hspace p)
  refine ⟨⟨4 * T + 2, runsInTime_iff_halted.mp htime', ?_⟩, htime', hspace'⟩
  let p' : tm.toMultiTapeNTM.simOnDelimitedPrefix.ComputationPath (delimit u ++ v) :=
    MultiTapeNTM.ComputationPath.ofDeterministic tm.simOnDelimitedPrefix
      (delimit u ++ v) (4 * T + 2)
  obtain ⟨p, hlen, hlast, -⟩ := exists_compPath_prefix_fwd p'
  have hTp : T ≤ p.time := by
    have hpt : p'.time = 4 * T + 2 := rfl
    rw [hpt] at hlen
    omega
  have hp_out : p.last.output = out := by
    rw [MultiTapeTM.computationPath_last_eq_runFrom p]
    exact (MultiTapeTM.ComputesInTimeAndSpace.runFrom_of_le
      ⟨⟨t, hhalt, hout⟩, htime, hspace⟩ hTp).2
  have hp'_last : p'.last = tm.simOnDelimitedPrefix.runFrom
      (tm.simOnDelimitedPrefix.initCfg (delimit u ++ v)) (4 * T + 2) :=
    MultiTapeTM.computationPath_last_eq_runFrom (tm := tm.simOnDelimitedPrefix) p'
  exact (hp'_last ▸ hlast.output).trans hp_out

/-- `ntm.simOnDelimitedPrefix` decides `{p | p.1 ∈ A}` on `encProd enc encBits` within time
`4 * t p.1 + 2`, completely independent of the suffix `p.2`. -/
theorem MultiTapeNTM.simOnDelimitedPrefix_decidesInTime {k : ℕ} {State : Type*} {α : Type*}
    {enc : α ↪ List Bool} {A : Set α} {t : α → ℕ} {ntm : MultiTapeNTM k Bool State}
    (h : ntm.DecidesInTime enc A t) :
    ntm.simOnDelimitedPrefix.DecidesInTime (encProd enc encBits) (Prod.fst ⁻¹' A)
      (fun p => 4 * t p.1 + 2) := by
  intro p
  refine ⟨fun (p' : ntm.simOnDelimitedPrefix.ComputationPath (delimit (enc p.1) ++ p.2)) hp' => ?_,
    ?_⟩
  · change 4 * t p.1 + 2 ≤ p'.time at hp'
    obtain ⟨q, hlen, hlast, -⟩ := exists_compPath_prefix_fwd p'
    exact (prefixMatch_halted_iff hlast).mpr ((h p.1).1 q (by omega))
  · rw [Set.mem_preimage, (h p.1).2]
    constructor
    · rintro ⟨q, hqhalt, hqout⟩
      obtain ⟨p', hlast, -⟩ := exists_compPath_prefix_bwd (v := p.2) q
      exact ⟨p', (prefixMatch_halted_iff hlast).mpr hqhalt, hlast.output.trans hqout⟩
    · rintro ⟨p', hp'halt, hp'out⟩
      obtain ⟨q, -, hlast, -⟩ := exists_compPath_prefix_fwd p'
      exact ⟨q, (prefixMatch_halted_iff hlast).mp hp'halt, hlast.output.symm.trans hp'out⟩

/-! ### 4. Prefix invariance of closed coin replay -/

/-- When `coins.length ≤ x.length`, a closed saved-coin replay on `x ++ y` cannot reach `y`, so
`machine.runClosedCoins coins (x ++ y) = machine.runClosedCoins coins x`. -/
theorem MultiTapePTM.runClosedCoins_append_of_length_le {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (x y coins : List Bool) (hc : coins.length ≤ x.length) :
    machine.runClosedCoins coins (x ++ y) = machine.runClosedCoins coins x := by
  suffices h : ∀ (cs : List Bool)
      (c₁ : MultiTapeMachine.Config k Bool State Empty x)
      (c₂ : MultiTapeMachine.Config k Bool State Empty (x ++ y)),
      c₁.tapes.Matches c₂.tapes → c₁.tapes.inputPos.val + cs.length ≤ x.length + 1 →
      (machine.runClosedConfigFromCoins cs c₁).tapes.Matches
        (machine.runClosedConfigFromCoins cs c₂).tapes by
    have h1 : (machine.initialConfig x).tapes.inputPos.val = 1 := by
      simp [MultiTapeMachine.initialConfig, Cfg.init]
    exact (h coins (machine.initialConfig x) (machine.initialConfig (x ++ y))
      (Cfg.Matches.init _) (by omega)).output.symm
  intro cs
  induction cs with
  | nil => exact fun _ _ hm _ => hm
  | cons b cs ih =>
    intro c₁ c₂ hm hpos
    simp only [List.length_cons] at hpos
    simp only [MultiTapePTM.runClosedConfigFromCoins]
    refine ih _ _ ?_ ?_
    · cases hst : c₁.tapes.state with
      | none => simpa only [MultiTapeMachine.step, hst, hm.state.symm.trans hst] using hm
      | some q =>
        have hst2 : c₂.tapes.state = some q := hm.state.symm.trans hst
        have hread : c₁.tapes.inputSymbol = c₂.tapes.inputSymbol := by
          rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, ← hm.inputPos, inputAt,
            inputAt]
          split_ifs with hz
          · rfl
          · rw [List.getElem?_append_left (by omega)]
        have hwork : c₁.tapes.workTapeSymbols = c₂.tapes.workTapeSymbols :=
          funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
        have hans : c₁.answerSymbols = c₂.answerSymbols := funext fun e => e.elim
        simp only [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, hst, hst2, hread, hwork, hans]
        cases htr : machine.tr q c₂.tapes.inputSymbol c₂.tapes.workTapeSymbols c₂.answerSymbols b
          with
        | query o _ => exact o.elim
        | step act _ _ =>
          exact hm.apply_action (by omega)
            (by simpa only [← hm.inputPos, List.length_append] using
              Nat.le_add_right_of_le (show c₁.tapes.inputPos.val ≤ x.length by omega)) act
    · have h1 : ((machine.withCoin b).step c₁).tapes.inputPos.val ≤ c₁.tapes.inputPos.val + 1 := by
        cases hst : c₁.tapes.state with
        | none => simp [MultiTapeMachine.step, hst]
        | some q =>
          simp only [MultiTapeMachine.step, MultiTapePTM.withCoin_tr, hst]
          cases htr : machine.tr q c₁.tapes.inputSymbol c₁.tapes.workTapeSymbols
              c₁.answerSymbols b with
          | query o _ => exact o.elim
          | step act _ _ =>
            dsimp only [MultiTapeMachine.Config.step]
            rw [Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
            rcases act.inputTape with _ | _ | _ <;>
              simp [moveInputPosNat] <;> omega
      dsimp only
      omega

/-! ### 5. Zero-space first-bit reader after a delimited prefix -/

/-- Control state for a 0-work-tape machine that skips `delimit x` and outputs the first bit
(defaulting to `false`) of the suffix `adv`. -/
inductive FirstBitAfterFrameState
  /-- Scanning a framing marker (`true` before a data bit, or terminating `false`). -/
  | skipMarker
  /-- Skipping one data bit after a `true` marker. -/
  | skipBit
  /-- Reading the first suffix bit immediately past the terminating `false`. -/
  | readFirst
  deriving DecidableEq

instance : Finite FirstBitAfterFrameState :=
  Finite.of_injective
    (fun s => match s with | .skipMarker => (0 : Fin 3) | .skipBit => 1 | .readFirst => 2)
    (fun a b h => by cases a <;> cases b <;> simp_all)

/-- Zero-work-tape deterministic machine reading the first suffix bit `adv.headD false` from
`delimit x ++ adv` in `2 * (x.length + 1)` steps and `0` work-tape space. -/
def firstBitAfterFrameTM : MultiTapeTM 0 Bool FirstBitAfterFrameState :=
  MultiTapeTM.ofTr .skipMarker fun q inp _ =>
    match q with
    | .skipMarker =>
      match inp with
      | some true =>
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .skipBit }
      | some false =>
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .readFirst }
      | none =>
        { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }
    | .skipBit =>
      match inp with
      | some _ =>
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .skipMarker }
      | none =>
        { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }
    | .readFirst =>
      match inp with
      | some b => { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }
      | none => { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }

private def fbCfg (w : List Bool) (st : Option FirstBitAfterFrameState)
    (pos : Fin (w.length + 2)) (out : List Bool) :
    Cfg 0 Bool FirstBitAfterFrameState w :=
  ⟨st, pos, Fin.elim0, Fin.elim0, out⟩

private lemma fbCfg_step_right {w : List Bool} {q q' : FirstBitAfterFrameState} {j : ℕ}
    {hj : j + 2 < w.length + 2} {sym : Option Bool}
    (hsym : w[j]? = sym)
    (htr : firstBitAfterFrameTM.tr q sym Fin.elim0 =
      { inputTape := 1, workTapes := Fin.elim0, output := none, state := some q' }) :
    firstBitAfterFrameTM.step (fbCfg w (some q) ⟨j + 1, by omega⟩ []) =
      fbCfg w (some q') ⟨j + 2, hj⟩ [] := by
  have hread : (fbCfg w (some q) ⟨j + 1, by omega⟩ []).inputSymbol = sym := by
    rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    simpa [fbCfg] using hsym
  rw [MultiTapeTM.step_of_state rfl, hread]
  have htr' : firstBitAfterFrameTM.tr q sym (fbCfg w (some q) ⟨j + 1, by omega⟩ []).workTapeSymbols
      = { inputTape := 1, workTapes := Fin.elim0, output := none, state := some q' } :=
    (congrArg (firstBitAfterFrameTM.tr q sym) (funext fun i : Fin 0 => i.elim0)).trans htr
  rw [htr']
  refine Cfg.ext_zero_tapes rfl (Fin.ext ?_) rfl
  simp only [Action.apply, fbCfg, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat,
    SignType.coe_one]
  omega

private lemma runFrom_firstBit_skip (x w : List Bool) (i : ℕ)
    (hw : w.drop i = delimit x ++ w.drop (i + 2 * x.length + 1))
    (hi : i + 2 * x.length + 2 < w.length + 2) :
    firstBitAfterFrameTM.runFrom (fbCfg w (some .skipMarker) ⟨i + 1, by omega⟩ [])
      (2 * x.length + 1) =
      fbCfg w (some .readFirst) ⟨i + 2 * x.length + 2, hi⟩ [] := by
  induction x generalizing i with
  | nil =>
    have h0 : w[i]? = some false := by
      have := congrArg List.head? hw
      simpa [List.head?_drop, delimit_nil] using this
    simp only [List.length_nil, mul_zero, add_zero, zero_add]
    rw [runFrom_one]
    exact fbCfg_step_right h0 (by simp [firstBitAfterFrameTM])
  | cons b x ih =>
    simp only [List.length_cons] at hi hw ⊢
    rw [delimit_cons] at hw
    have hwi : w[i]? = some true := by
      have := congrArg List.head? hw
      simpa [List.head?_drop] using this
    have hwi1 : w[i + 1]? = some b := by
      have h1 := congrArg (fun l => l.drop 1) hw
      rw [List.drop_drop, List.cons_append, List.drop_succ_cons, List.drop_zero] at h1
      have := congrArg List.head? h1
      simpa [List.head?_drop] using this
    have hdrop2 : w.drop (i + 2) = delimit x ++ w.drop (i + 2 + 2 * x.length + 1) := by
      have h2 := congrArg (fun l => l.drop 2) hw
      rw [List.drop_drop, List.cons_append, List.cons_append] at h2
      simpa [show i + 2 * (x.length + 1) + 1 = i + 2 + 2 * x.length + 1 by omega] using h2
    have hs1 := fbCfg_step_right (q := .skipMarker) (q' := .skipBit) (hj := by omega) hwi
      (by simp [firstBitAfterFrameTM])
    have hs2 := fbCfg_step_right (q := .skipBit) (q' := .skipMarker) (hj := by omega) hwi1
      (by simp [firstBitAfterFrameTM])
    rw [show 2 * (x.length + 1) + 1 = 1 + (1 + (2 * x.length + 1)) by omega,
      runFrom_add, runFrom_one, hs1, runFrom_add, runFrom_one, hs2, ih (i + 2) hdrop2 (by omega)]
    exact Cfg.ext_zero_tapes rfl (Fin.ext (by
      simp only [fbCfg]
      omega)) rfl

/-- `firstBitAfterFrameTM` computes `[adv.headD false]` on `delimit x ++ adv` in
`2 * (x.length + 1)` steps and `0` work-tape space. -/
theorem firstBitAfterFrameTM_computesInTimeAndSpace (x adv : List Bool) :
    firstBitAfterFrameTM.ComputesInTimeAndSpace (delimit x ++ adv) [adv.headD false]
      (2 * (x.length + 1)) 0 := by
  let w := delimit x ++ adv
  have hlen : w.length = 2 * x.length + 1 + adv.length := by
    rw [List.length_append, length_delimit]
  have hinit : firstBitAfterFrameTM.initCfg w =
      fbCfg w (some .skipMarker) ⟨0 + 1, by omega⟩ [] :=
    Cfg.ext_zero_tapes rfl rfl rfl
  have hdrop0 : w.drop 0 = delimit x ++ w.drop (0 + 2 * x.length + 1) := by
    rw [List.drop_zero, zero_add, ← length_delimit x, List.drop_left]
  have hskip := runFrom_firstBit_skip x w 0 hdrop0 (by omega)
  have hread : firstBitAfterFrameTM.step
      (fbCfg w (some .readFirst) ⟨0 + 2 * x.length + 2, by omega⟩ []) =
      fbCfg w none ⟨0 + 2 * x.length + 2, by omega⟩ [adv.headD false] := by
    have hsym : (fbCfg w (some .readFirst) ⟨0 + 2 * x.length + 2, by omega⟩ []).inputSymbol =
        adv[0]? := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      simp only [fbCfg, show 0 + 2 * x.length + 2 ≠ 0 by omega, ↓reduceIte,
        show 0 + 2 * x.length + 2 - 1 = (delimit x).length by
          rw [length_delimit]
          omega,
        w, List.getElem?_append_right le_rfl, Nat.sub_self]
    rw [MultiTapeTM.step_of_state rfl, hsym]
    cases adv with
    | nil =>
      refine Cfg.ext_zero_tapes
        (by simp [Action.apply, firstBitAfterFrameTM, fbCfg])
        (Fin.ext (by simp [Action.apply, firstBitAfterFrameTM, fbCfg]))
        (by simp [Action.apply, firstBitAfterFrameTM, fbCfg])
    | cons b bs =>
      refine Cfg.ext_zero_tapes
        (by simp [Action.apply, firstBitAfterFrameTM, fbCfg])
        (Fin.ext (by simp [Action.apply, firstBitAfterFrameTM, fbCfg]))
        (by simp [Action.apply, firstBitAfterFrameTM, fbCfg])
  have htot : firstBitAfterFrameTM.runFrom (firstBitAfterFrameTM.initCfg w) (2 * (x.length + 1)) =
      fbCfg w none ⟨0 + 2 * x.length + 2, by omega⟩ [adv.headD false] := by
    rw [hinit, show 2 * (x.length + 1) = (2 * x.length + 1) + 1 by omega,
      runFrom_add, hskip, runFrom_one, hread]
  refine ⟨⟨2 * (x.length + 1), by
      rw [htot]
      rfl, by
      rw [htot]
      rfl⟩,
    runsInTime_iff_halted.mpr (by
      rw [htot]
      rfl),
    fun p => by simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]⟩

end Turing
