/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Reading a framed unary symbol from a physical cursor with bounded work

A unary symbol of value `a` has `2 * a` true bits between separators. A prepared unary capacity
tape limits the scan. Each pair of input bits advances this tape once and emits one unary bit.
Both heads then retrace just the traversed positions without inspecting the rest of the symbol.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

/-- The forward and backward passes each process one unary cell per two input steps. -/
inductive UnaryCursorReadState
  | enter | tag | count | second | rewind | backSecond
  deriving DecidableEq, Fintype


/-- Emit the option tag and truncated unary value. Restore the work and input heads. -/
def unaryCursorRead : MultiTapeMachine 1 Bool UnaryCursorReadState Empty Id :=
  ofTr .enter fun state inp work =>
    match state with
    | .enter => ⟨1, fun _ => (none, 0), none, some .tag⟩
    | .tag => if inp.isNone then ⟨-1, fun _ => (none, 0), none, none⟩
      else ⟨0, fun _ => (none, 0), some true, some .count⟩
    | .count =>
      if inp = some true ∧ work 0 = some true then
        ⟨1, fun _ => (none, 1), some true, some .second⟩
      else ⟨-1, fun _ => (none, -1), none, some .rewind⟩
    | .second => ⟨1, fun _ => (none, 0), none, some .count⟩
    | .rewind => if (work 0).isSome then ⟨-1, fun _ => (none, 0), none, some .backSecond⟩
      else ⟨0, fun _ => (none, 1), none, none⟩
    | .backSecond => ⟨-1, fun _ => (none, -1), none, some .rewind⟩

end Turing.MultiTapeMachine

namespace Turing.MultiTapeTM

open MultiTapeMachine (unaryCursorRead UnaryCursorReadState toTM_ofTr)

private abbrev rcfg (input : List Bool) (p : Fin (input.length + 2)) (cap : ℕ)
    (q : Option UnaryCursorReadState) (w : ℤ) (out : List Bool) :
    Cfg 1 Bool UnaryCursorReadState input :=
  ⟨q, p, fun _ => tapeOfList (List.replicate cap true), fun _ => w, out⟩

private theorem workBit (cap k : ℕ) (hk : k < cap) :
    tapeOfList (List.replicate cap true) (k : ℤ) = some true := by
  simp [tapeOfList_ofNat, hk]

private theorem run_pairs (input : List Bool) (pos : ℕ → Fin (input.length + 2)) (cap n : ℕ)
    (out : List Bool) (hcap : n ≤ cap)
    (hfor : ∀ i, 1 ≤ i → i ≤ 2 * n → moveInputPos (pos i) 1 = pos (i + 1))
    (hbit : ∀ i < n, inputSymbolAt input (pos (2 * i + 1)) = some true) :
    unaryCursorRead.toTM.runFrom (rcfg input (pos 1) cap (some .count) 0 out) (2 * n) =
      rcfg input (pos (2 * n + 1)) cap (some .count) n (out ++ List.replicate n true) := by
  induction n with
  | zero => simp [runFrom]
  | succ n ih =>
    have h₁ := hfor (2 * n + 1) (by omega) (by omega)
    have h₂ := hfor (2 * n + 1 + 1) (by omega) (by omega)
    have hs : unaryCursorRead.toTM.step (rcfg input (pos (2 * n + 1)) cap (some .count) n
        (out ++ List.replicate n true)) =
        rcfg input (pos (2 * n + 1 + 1)) cap (some .second) (n + 1)
          (out ++ List.replicate (n + 1) true) := by
      rw [step_of_state rfl, inputSymbol_eq_inputSymbolAt]
      tm_step [unaryCursorRead, toTM_ofTr, rcfg, hbit n (by omega), workBit cap n (by omega),
        h₁, List.replicate_succ', List.append_assoc]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, runFrom_succ, runFrom_succ,
      ih (by omega) (fun i hi hi' => hfor i hi (by omega)) (fun i hi => hbit i (by omega)),
      hs, step_of_state rfl]
    tm_step [unaryCursorRead, toTM_ofTr, rcfg, h₂]

private theorem run_back (input : List Bool) (pos : ℕ → Fin (input.length + 2)) (cap n : ℕ)
    (out : List Bool) (hcap : n ≤ cap)
    (hback : ∀ i < 2 * n, moveInputPos (pos (i + 1)) (-1) = pos i) :
    unaryCursorRead.toTM.runFrom (rcfg input (pos (2 * n)) cap (some .rewind) ((n : ℤ) - 1) out)
      (2 * n + 1) = rcfg input (pos 0) cap none 0 out := by
  induction n with
  | zero =>
    change unaryCursorRead.toTM.runFrom (rcfg input (pos 0) cap (some .rewind) (-1) out) 1 = _
    rw [runFrom_one, step_of_state rfl]
    have hb : tapeOfList (List.replicate cap true) (-1) = none := rfl
    tm_step [unaryCursorRead, toTM_ofTr, rcfg, hb]
  | succ n ih =>
    have h₁ := hback (2 * n + 1) (by omega)
    have h₂ := hback (2 * n) (by omega)
    have hs : unaryCursorRead.toTM.step
        (rcfg input (pos (2 * n + 1 + 1)) cap (some .rewind) n out) =
        rcfg input (pos (2 * n + 1)) cap (some .backSecond) n out := by
      rw [step_of_state rfl]
      tm_step [unaryCursorRead, toTM_ofTr, rcfg, workBit cap n (by omega), h₁]
    have ht : unaryCursorRead.toTM.step
        (rcfg input (pos (2 * n + 1)) cap (some .backSecond) n out) =
        rcfg input (pos (2 * n)) cap (some .rewind) ((n : ℤ) - 1) out := by
      rw [step_of_state rfl]
      tm_step [unaryCursorRead, toTM_ofTr, rcfg, h₂]
    have htwo : unaryCursorRead.toTM.runFrom (rcfg input (pos (2 * n + 1 + 1)) cap
        (some .rewind) n out) (1 + 1) =
        rcfg input (pos (2 * n)) cap (some .rewind) ((n : ℤ) - 1) out :=
      by rw [runFrom_succ, runFrom_one, hs, ht]
    rw [show 2 * (n + 1) + 1 = (1 + 1) + (2 * n + 1) by omega, runFrom_add,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, show (((n + 1 : ℕ) : ℤ) - 1) = n by omega,
      htwo]
    exact ih (by omega) fun i hi => hback i (by omega)

private theorem read_frame (pre post : List Bool) (len i : ℕ) (hi : i ≤ len) :
    (pre ++ false :: (List.replicate len true ++ false :: post))[pre.length + 1 + i]? =
      some (decide (i < len)) := by
  rw [List.getElem?_append_right (by omega), show pre.length + 1 + i - pre.length = i + 1 by omega]
  simp only [List.getElem?_cons_succ]
  by_cases h : i < len
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · obtain rfl : i = len := by omega
    simp

/-- On a real unary token, return the option-encoded minimum and restore both heads. Only
the visited prefix contributes to either resource, even if the token continues arbitrarily far. -/
theorem transformsTapesAt_unaryCursorRead (pre post : List Bool) (a cap : ℕ) :
    TransformsTapesAt unaryCursorRead.toTM
      (fun input p ws => input = pre ++ false :: (List.replicate (2 * a) true ++ false :: post) ∧
        p.val = pre.length + 1 ∧ ws 0 = List.replicate cap true)
      (fun _ p ws p' ws' e => p' = p ∧ ws' = ws ∧ e = Universal.eSym (some (min a cap)))
      (4 * min a cap + 4) (4 * min a cap + 5) := by
  rintro input p ws out ⟨rfl, hp, hws⟩
  let input := pre ++ false :: (List.replicate (2 * a) true ++ false :: post)
  have hlen : input.length = pre.length + 2 * a + post.length + 2 := by simp [input]; omega
  let pos (i : ℕ) : Fin (input.length + 2) :=
    ⟨pre.length + 1 + min i (2 * a + 1), by have := Nat.min_le_right i (2 * a + 1); omega⟩
  let n := min a cap
  have hna : n ≤ a := Nat.min_le_left ..
  have hnc : n ≤ cap := Nat.min_le_right ..
  have hfor (i : ℕ) (hi : i ≤ 2 * a) : moveInputPos (pos i) 1 = pos (i + 1) := by
    apply Fin.ext
    simp [pos, val_moveInputPos_pos]; omega
  have hback (i : ℕ) (hi : i ≤ 2 * a) : moveInputPos (pos (i + 1)) (-1) = pos i := by
    apply Fin.ext
    simp [pos, val_moveInputPos_neg]; omega
  have hbit (i : ℕ) (hi : i ≤ 2 * a) :
      inputSymbolAt input (pos (i + 1)) = some (decide (i < 2 * a)) := by
    simp only [inputSymbolAt, pos, Nat.min_eq_left (show i + 1 ≤ 2 * a + 1 by omega)]
    rw [ite_eq_right (by omega), show pre.length + 1 + (i + 1) - 1 = pre.length + 1 + i by omega]
    exact read_frame pre post (2 * a) i hi
  have hpos : pos 0 = p := by apply Fin.ext; simpa [pos] using hp.symm
  have hraw (i : Fin 1) : ws i = List.replicate cap true := Subsingleton.elim i 0 ▸ hws
  have hfirst : unaryCursorRead.toTM.step (rcfg input (pos 0) cap (some .enter) 0 out) =
      rcfg input (pos 1) cap (some .tag) 0 out := by
    rw [step_of_state rfl]
    tm_step [unaryCursorRead, toTM_ofTr, rcfg, hfor 0 (by omega)]
  have htag : unaryCursorRead.toTM.step (rcfg input (pos 1) cap (some .tag) 0 out) =
      rcfg input (pos 1) cap (some .count) 0 (out ++ [true]) := by
    rw [step_of_state rfl, inputSymbol_eq_inputSymbolAt]
    tm_step [unaryCursorRead, toTM_ofTr, rcfg, hbit 0 (by omega), Option.isNone_some]
  have hread := run_pairs input pos cap n (out ++ [true]) hnc (fun i _ hi => hfor i (by omega))
    (fun i hi => by rw [hbit (2 * i) (by omega)]; simp; omega)
  let out' := (out ++ [true]) ++ List.replicate n true
  have hstop : unaryCursorRead.toTM.step (rcfg input (pos (2 * n + 1)) cap (some .count) n out') =
      rcfg input (pos (2 * n)) cap (some .rewind) ((n : ℤ) - 1) out' := by
    have hex : ¬(inputSymbolAt input (pos (2 * n + 1)) = some true ∧
        tapeOfList (List.replicate cap true) (n : ℤ) = some true) := by
      rw [hbit (2 * n) (by omega)]
      by_cases ha : n = a
      · simp [ha]
      · have hc : n = cap := by dsimp [n] at *; omega
        simp [hc]
    rw [step_of_state rfl, inputSymbol_eq_inputSymbolAt]
    tm_step [unaryCursorRead, toTM_ofTr, rcfg, hex, hback (2 * n) (by omega)]
  have hreturn := run_back input pos cap n out' hnc (fun i hi => hback i (by omega))
  refine ⟨p, ws, Universal.eSym (some n), ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · have hstart : wordsCfgAt input p (some unaryCursorRead.toTM.q₀) ws out =
        rcfg input (pos 0) cap (some .enter) 0 out := by simp [wordsCfgAt, rcfg, hpos, hraw]; rfl
    have hend : wordsCfgAt input p (none : Option UnaryCursorReadState) ws
        (out ++ Universal.eSym (some n)) = rcfg input (pos 0) cap none 0 out' := by
      simp [wordsCfgAt, rcfg, hpos, hraw, out', Universal.eSym, encOption_some, encUnary_apply]
    rw [hstart, hend]
    rw [show 4 * min a cap + 4 = 1 + (1 + (2 * n + (1 + (2 * n + 1)))) by dsimp [n]; omega,
      runFrom_add, runFrom_one, hfirst, runFrom_add, runFrom_one, htag, runFrom_add, hread,
      runFrom_add, runFrom_one, hstop, hreturn]
  · exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one _).trans_eq
      (show 1 * (4 * min a cap + 4 + 1) = _ by omega)

/-- At the last separator the physical right blank emits the empty option encoding. Only one
probe and its return step are needed. The capacity work tape is untouched. -/
theorem transformsTapesAt_unaryCursorRead_end (pre : List Bool) :
    TransformsTapesAt unaryCursorRead.toTM
      (fun input p _ => input = pre ++ [false] ∧ p.val = pre.length + 1)
      (fun _ p ws p' ws' e => p' = p ∧ ws' = ws ∧ e = Universal.eSym none) 2 3 := by
  rintro input p ws out ⟨rfl, hp⟩
  let input := pre ++ [false]
  let last : Fin (input.length + 2) := ⟨input.length + 1, by omega⟩
  have hr : moveInputPos p 1 = last := by
    apply Fin.ext; simp [last, input, hp, val_moveInputPos_pos]
  have hl : moveInputPos last (-1) = p := by
    apply Fin.ext; simp [last, input, hp, val_moveInputPos_neg]
  have hstep : unaryCursorRead.toTM.step (wordsCfgAt input p (some .enter) ws out) =
      wordsCfgAt input last (some .tag) ws out := by
    rw [step_of_state rfl]
    tm_step [unaryCursorRead, toTM_ofTr, wordsCfgAt, hr]
  have hblank : (wordsCfgAt input last (some UnaryCursorReadState.tag) ws out).inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (.inr rfl)
  refine ⟨p, ws, Universal.eSym none, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · change unaryCursorRead.toTM.runFrom (wordsCfgAt input p (some .enter) ws out) 2 = _
    rw [runFrom_succ, runFrom_one, hstep, step_of_state rfl, hblank]
    tm_step [unaryCursorRead, toTM_ofTr, wordsCfgAt, hl, Universal.eSym, encOption_none,
      Option.isNone_none]
  · exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one _).trans_eq (show 1 * (2 + 1) = 3 by rfl)

end Turing.MultiTapeTM
