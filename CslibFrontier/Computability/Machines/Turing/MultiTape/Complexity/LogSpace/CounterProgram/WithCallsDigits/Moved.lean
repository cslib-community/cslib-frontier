/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Digits at a moved cursor

A cursor lives in the global registers of a counter program with calls. A *move* procedure moves
it through a port to another cursor and returns a token; called with the token, it moves the
cursor back. The move may fail, and then it keeps the cursor. Such a move need not be invertible
as a map of cursors: the token names the start among the cursors that reach the same target, as
for the capped move of a predecessor tour (`Turing.CounterProgram.WithCalls.Tour.capMove`).

Two digit procedures (`Turing.CounterProgram.WithCalls.Digits.DigitProc`) use a move:

* `movedBody` moves the cursor, asks a digit procedure for the digit at the moved cursor, and
  moves back with the token. This is the operand at the far end of a move, for example the right
  factor of a product line read at the position reached by its left factor.
* `probeBody` moves the cursor and moves back at once, to test that the move succeeds, and then
  asks a digit procedure at the cursor it started from. A digit that is zero unless a move
  succeeds is asked in this way.

Both answer the zero digit if the move fails. While a call waits, they keep two registers: the
port or a digit, and the token. So a waiting frame costs `movedCost K`, which depends only on the
bound `K` of ports and tokens and not on the cursor or the rest of the global registers. With
operands of budget `D * t + b` and a move of budget `nM`, the budget is
`D * t + (max b nM + movedCost K)`: nesting adds a constant per level.

The cursor is read from the global registers by `get` and written by `set`: a successful move
writes the moved cursor, and the move back restores the global registers exactly.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.movedBody`,
  `Turing.CounterProgram.WithCalls.Digits.probeBody`: the bodies.
* `Turing.CounterProgram.WithCalls.Digits.MovedHyp`: the hypotheses on the move procedure.
* `Turing.CounterProgram.WithCalls.Digits.MovedOk`: global registers after a successful move.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.movedBody_digitProc`: the digit at the moved cursor.
* `Turing.CounterProgram.WithCalls.Digits.probeBody_digitProc`: the digit at the start cursor if
  the move succeeds, and zero otherwise.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

variable {P : WithCalls} {w : List Bool} {W G : ℕ} {σ : Type}

/-- The numbers that a digit at a moved cursor uses: the move procedure, the digit procedure that
it asks, and the global register that holds the port. The move procedure moves through port `p`
on the arguments `[0, p]` and back with token `q` on the arguments `[1, q]`. -/
structure MovedIdx where
  /-- The move procedure. -/
  move : ℕ
  /-- The digit procedure that is asked. -/
  digit : ℕ
  /-- The global register of the port. -/
  port : ℕ

/-- Move the cursor through the port, ask the digit procedure (value in local register `0`) and
move back with the token (local register `1` holds one more than it); the code `6` of the zero
digit if the move fails. -/
@[expose] def movedBody (a : MovedIdx) : Stmt :=
  .seq (.load 1 a.port) <| .seq (.call 1 a.move [.const 0, .reg 1]) <|
  .ite (.reg 1) (.const 1) (.assign 0 (.const 6)) <|
  .seq (.call 0 a.digit []) (.call 1 a.move [.const 1, .sub (.reg 1) (.const 1)])

/-- Move the cursor through the port and back, then ask the digit procedure at the cursor; the
code `6` of the zero digit if the move fails. -/
@[expose] def probeBody (a : MovedIdx) : Stmt :=
  .seq (.load 1 a.port) <| .seq (.call 1 a.move [.const 0, .reg 1]) <|
  .ite (.reg 1) (.const 1) (.assign 0 (.const 6)) <|
  .seq (.call 1 a.move [.const 1, .sub (.reg 1) (.const 1)]) (.call 0 a.digit [])

/-- The hypotheses on the move procedure, with the place register `pl`, the base global registers
`Ok`, the cursor read by `get` and written by `set`, the move `up` of cursors through the port
`p`, ports and tokens below `K`, the specification `SM` of the move procedure and its budget
`nM`. From the global registers `write g pl j` the move procedure, on `[0, p]`, ends with the
cursor moved by `up` and the token plus one, or with `0` and unchanged registers; on `[1, q]`
after a move with token `q`, it ends with the global registers it started from. -/
structure MovedHyp (P : WithCalls) (w : List Bool) (W G : ℕ) (a : MovedIdx) (pl : ℕ)
    (Ok : List ℕ → Prop) (get : List ℕ → σ) (set : List ℕ → σ → List ℕ)
    (up : σ → Option (ℕ × σ)) (p K : ℕ) (SM : Spec) (nM : ℕ) : Prop where
  port {g : List ℕ} (j : ℕ) : Ok g → (write g pl j).getD a.port 0 = p
  p_lt : p < K
  move (g args : List ℕ) : SM.HoldsAt P w W G a.move g args
  up_pre {g : List ℕ} (j : ℕ) : Ok g →
    SM.pre a.move (write g pl j) [0, p] ∧ SM.need a.move (write g pl j) [0, p] ≤ nM
  up_post {g : List ℕ} {j : ℕ} {g' : List ℕ} {v : ℕ} : Ok g →
    SM.post a.move (write g pl j) [0, p] g' v →
      match up (get g) with
      | none => g' = write g pl j ∧ v = 0
      | some (q, z) => g' = write (set g z) pl j ∧ v = q + 1 ∧ q < K
  down_pre {g : List ℕ} {j q : ℕ} {z : σ} : Ok g → up (get g) = some (q, z) →
    SM.pre a.move (write (set g z) pl j) [1, q] ∧
      SM.need a.move (write (set g z) pl j) [1, q] ≤ nM
  down_post {g : List ℕ} {j q : ℕ} {z : σ} {g' : List ℕ} {v : ℕ} : Ok g →
    up (get g) = some (q, z) → SM.post a.move (write (set g z) pl j) [1, q] g' v →
      g' = write g pl j ∧ v ≤ K

/-- The base global registers after a successful move from base global registers with `Ok`. -/
@[expose] def MovedOk (Ok : List ℕ → Prop) (get : List ℕ → σ) (set : List ℕ → σ → List ℕ)
    (up : σ → Option (ℕ × σ)) (g : List ℕ) : Prop :=
  ∃ g₀ q z, Ok g₀ ∧ up (get g₀) = some (q, z) ∧ g = set g₀ z

/-- The hypotheses hold on fewer base global registers. -/
theorem MovedHyp.mono {P : WithCalls} {w : List Bool} {W G : ℕ} {a : MovedIdx} {pl : ℕ}
    {Ok Ok' : List ℕ → Prop} {get : List ℕ → σ} {set : List ℕ → σ → List ℕ}
    {up : σ → Option (ℕ × σ)} {p K : ℕ} {SM : Spec} {nM : ℕ}
    (h : MovedHyp P w W G a pl Ok get set up p K SM nM) (hOk : ∀ g, Ok' g → Ok g) :
    MovedHyp P w W G a pl Ok' get set up p K SM nM where
  port j hg := h.port j (hOk _ hg)
  p_lt := h.p_lt
  move := h.move
  up_pre j hg := h.up_pre j (hOk _ hg)
  up_post hg := h.up_post (hOk _ hg)
  down_pre hg := h.down_pre (hOk _ hg)
  down_post hg := h.down_post (hOk _ hg)

/-- The cost of a waiting frame of `movedBody` and `probeBody`: two registers with values at most
`K + 12`, plus one. -/
abbrev movedCost (K : ℕ) : ℕ := 2 * (2 * (encNat (K + 12)).length + 1) + 1

/-- A call of a procedure that meets its specification, with the width of its value bounded. -/
private theorem runs_call_spec {S : Spec} {g r : List ℕ} {i p n V : ℕ} {args : List Expr}
    (hS : S.HoldsAt P w W G p g (args.map (·.eval r))) (hpre : S.pre p g (args.map (·.eval r)))
    (hfit : Fits W G (g, r)) (hn : width r + 1 + S.need p g (args.map (·.eval r)) ≤ n)
    (hV : ∀ g' v, S.post p g (args.map (·.eval r)) g' v → v ≤ V)
    (hW : ∀ v ≤ V, width (write r i v) ≤ W) :
    ∃ g' v, P.Runs w W G (.call i p args) (g, r) n (g', write r i v) ∧
      S.post p g (args.map (·.eval r)) g' v := by
  obtain ⟨⟨g', r'⟩, hr, hq⟩ := hS hpre _ rfl
  exact ⟨g', _, .call hfit hr ⟨hr.fits_end.1, hW _ (hV _ _ hq)⟩ hn, hq⟩

private theorem width_two {K a b : ℕ} (ha : a ≤ K + 12) (hb : b ≤ K + 12) :
    width [a, b] ≤ 2 * (2 * (encNat (K + 12)).length + 1) :=
  width_le_of_le (N := K + 12) (by simp [ha, hb]) (by simp)

variable {a : MovedIdx} {pl : ℕ} {Ok : List ℕ → Prop} {get : List ℕ → σ}
  {set : List ℕ → σ → List ℕ} {up : σ → Option (ℕ × σ)} {p K : ℕ} {SM : Spec} {nM : ℕ}

/-- The first two statements of both bodies: load the port and move through it. If the move
fails the registers are unchanged and local register `1` holds `0`; otherwise the cursor is moved
and local register `1` holds the token plus one. -/
private theorem runs_load_move (h : MovedHyp P w W G a pl Ok get set up p K SM nM)
    (hW : 2 * (2 * (encNat (K + 12)).length + 1) ≤ W) {g : List ℕ} (hg : Ok g) {t n : ℕ}
    (hG : width (write g pl t) ≤ G) (hn : movedCost K + nM ≤ n) :
    ∃ g' v, (∀ s x', P.Runs w W G s (g', [0, v]) n x' →
      P.Runs w W G (.seq (.load 1 a.port) (.seq (.call 1 a.move [.const 0, .reg 1]) s))
        (write g pl t, []) n x') ∧ width g' ≤ G ∧
      match up (get g) with
      | none => g' = write g pl t ∧ v = 0
      | some (q, z) => g' = write (set g z) pl t ∧ v = q + 1 ∧ q < K := by
  have hcost : movedCost K = 2 * (2 * (encNat (K + 12)).length + 1) + 1 := rfl
  have hp := h.port t hg
  have hpK := h.p_lt
  have hl : P.Runs w W G (.load 1 a.port) (write g pl t, []) n (write g pl t, [0, p]) := by
    have := Runs.load (P := P) (w := w) (n := n) (i := 1) (j := a.port) (g := write g pl t)
      (r := []) ⟨hG, by simp⟩ ⟨hG, by
        simpa [write, hp] using
          (width_two (K := K) (a := 0) (b := p) (by omega) (by omega)).trans hW⟩
    simpa [write, hp] using this
  have hargs : ([.const 0, .reg 1] : List Expr).map (·.eval [0, p]) = [0, p] := rfl
  obtain ⟨hpre, hneed⟩ := h.up_pre t hg
  obtain ⟨g', v, hr, hq⟩ := runs_call_spec (P := P) (S := SM) (i := 1) (V := K + 12)
    (args := [.const 0, .reg 1]) (r := [0, p]) (n := n) (h.move _ _) hpre
    ⟨hG, (width_two (K := K) (by omega) (by omega)).trans hW⟩
    (by
      simp only [hargs]
      have := width_two (K := K) (a := 0) (b := p) (by omega) (by omega)
      omega)
    (fun g' v hq => by
      simp only [hargs] at hq
      have := h.up_post hg hq
      split at this <;> omega)
    (fun v hv => by simpa [write] using (width_two (K := K) (a := 0) (by omega) hv).trans hW)
  simp only [hargs] at hq
  exact ⟨g', v, fun _ _ hs => .seq hl (.seq (by simpa [write] using hr) hs), hr.fits_end.1,
    h.up_post hg hq⟩

/-- **The digit at a moved cursor.** If the body at `self` is `movedBody a`, the move procedure
meets `Turing.CounterProgram.WithCalls.Digits.MovedHyp` and the procedure at `a.digit` answers
the digits `y` at the global registers after a successful move, then `self` answers the digits
of `y` after the move `up` of the cursor, or zero if it fails. -/
theorem movedBody_digitProc {self J D b : ℕ} {y : List ℕ → ℕ → ℤ}
    (hb : P.body self = movedBody a) (h : MovedHyp P w W G a pl Ok get set up p K SM nM)
    (hd : DigitProc P w W G pl a.digit (MovedOk Ok get set up) y J D b)
    (hy : ∀ g, MovedOk Ok get set up g → IsSignedStream (y g))
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hW : 2 * (2 * (encNat (K + 12)).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok (fun g j => (up (get g)).elim 0 fun r => y (set g r.2) j) J D
      (max b nM + movedCost K) := by
  intro g hg t ht _ rfl
  rw [hb]
  have hcost : movedCost K = 2 * (2 * (encNat (K + 12)).length + 1) + 1 := rfl
  obtain ⟨g₁, v, hr₁, hG₁, hq₁⟩ := runs_load_move h hW hg (hG g hg t ht)
    (n := D * t + (max b nM + movedCost K))
    (by omega)
  rcases hup : up (get g) with _ | ⟨q, z⟩
  · rw [hup] at hq₁
    obtain ⟨rfl, rfl⟩ := hq₁
    have ha : P.Runs w W G (.assign 0 (.const 6)) (write g pl t, [0, 0])
        (D * t + (max b nM + movedCost K)) (write g pl t, [6, 0]) :=
      .assign ⟨hG g hg t ht, (width_two (K := K) (a := 0) (b := 0) (by omega) (by omega)).trans hW⟩
        ⟨hG g hg t ht, (width_two (K := K) (a := 6) (b := 0) (by omega) (by omega)).trans hW⟩
    exact ⟨_, hr₁ _ _ (.ite_lt (by simp [List.getD_cons_succ, List.getD_cons_zero]) ha), rfl,
      by simp [List.getD_cons_zero, hup, code]⟩
  · rw [hup] at hq₁
    obtain ⟨rfl, rfl, hqK⟩ := hq₁
    have hm : MovedOk Ok get set up (set g z) := ⟨g, q, z, hg, hup, rfl⟩
    have hc : code (y (set g z) t) ≤ K + 12 := (code_le (hy _ hm t)).trans (by omega)
    have hdig := hd.runs_call (i := 0) (r := [0, q + 1]) (n := D * t + (max b nM + movedCost K))
      hm ht ⟨hG₁, (width_two (K := K) (by omega) (by omega)).trans hW⟩
      ⟨hG₁, by simpa [write] using (width_two (K := K) hc (by omega)).trans hW⟩
      (by have := width_two (K := K) (a := 0) (b := q + 1) (by omega) (by omega); omega)
    simp only [write, List.tail_cons] at hdig
    obtain ⟨hpre, hneed⟩ := h.down_pre (j := t) hg hup
    have hargs : ([.const 1, .sub (.reg 1) (.const 1)] : List Expr).map
        (·.eval [code (y (set g z) t), q + 1]) = [1, q] := rfl
    obtain ⟨g₂, v₂, hr₂, hq₂⟩ := runs_call_spec (P := P) (S := SM) (i := 1) (V := K + 12)
      (args := [.const 1, .sub (.reg 1) (.const 1)]) (r := [code (y (set g z) t), q + 1])
      (n := D * t + (max b nM + movedCost K)) (h.move _ _) hpre
      ⟨hG₁, (width_two (K := K) hc (by omega)).trans hW⟩
      (by simp only [hargs]; have := width_two (K := K) hc (show q + 1 ≤ K + 12 by omega); omega)
      (fun g' v hq => by simp only [hargs] at hq; have := (h.down_post hg hup hq).2; omega)
      (fun v hv => by simpa [write] using (width_two (K := K) hc hv).trans hW)
    simp only [hargs] at hq₂
    obtain ⟨rfl, -⟩ := h.down_post hg hup hq₂
    exact ⟨_, hr₁ _ _ (.ite_ge (by simp [List.getD_cons_succ, List.getD_cons_zero])
      (.seq hdig hr₂)), rfl, by simp [write, hup, List.getD_cons_zero]⟩

/-- **The digit at the start cursor after a probe.** If the body at `self` is `probeBody a`, the
move procedure meets `Turing.CounterProgram.WithCalls.Digits.MovedHyp` and the procedure at
`a.digit` answers the digits `y` where the move succeeds, then `self` answers the digits of `y`
where the move succeeds, and zero elsewhere. -/
theorem probeBody_digitProc {self J D b : ℕ} {y : List ℕ → ℕ → ℤ}
    (hb : P.body self = probeBody a) (h : MovedHyp P w W G a pl Ok get set up p K SM nM)
    (hd : DigitProc P w W G pl a.digit (fun g => Ok g ∧ (up (get g)).isSome) y J D b)
    (hy : ∀ g, Ok g → (up (get g)).isSome → IsSignedStream (y g))
    (hG : ∀ g, Ok g → ∀ j ≤ J, width (write g pl j) ≤ G)
    (hW : 2 * (2 * (encNat (K + 12)).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok (fun g j => (up (get g)).elim 0 fun _ => y g j) J D
      (max b nM + movedCost K) := by
  intro g hg t ht _ rfl
  rw [hb]
  have hcost : movedCost K = 2 * (2 * (encNat (K + 12)).length + 1) + 1 := rfl
  obtain ⟨g₁, v, hr₁, hG₁, hq₁⟩ := runs_load_move h hW hg (hG g hg t ht)
    (n := D * t + (max b nM + movedCost K))
    (by omega)
  rcases hup : up (get g) with _ | ⟨q, z⟩
  · rw [hup] at hq₁
    obtain ⟨rfl, rfl⟩ := hq₁
    have ha : P.Runs w W G (.assign 0 (.const 6)) (write g pl t, [0, 0])
        (D * t + (max b nM + movedCost K)) (write g pl t, [6, 0]) :=
      .assign ⟨hG g hg t ht, (width_two (K := K) (a := 0) (b := 0) (by omega) (by omega)).trans hW⟩
        ⟨hG g hg t ht, (width_two (K := K) (a := 6) (b := 0) (by omega) (by omega)).trans hW⟩
    exact ⟨_, hr₁ _ _ (.ite_lt (by simp [List.getD_cons_succ, List.getD_cons_zero]) ha), rfl,
      by simp [List.getD_cons_zero, hup, code]⟩
  · rw [hup] at hq₁
    obtain ⟨rfl, rfl, hqK⟩ := hq₁
    obtain ⟨hpre, hneed⟩ := h.down_pre (j := t) hg hup
    have hargs : ([.const 1, .sub (.reg 1) (.const 1)] : List Expr).map
        (·.eval [0, q + 1]) = [1, q] := rfl
    obtain ⟨g₂, v₂, hr₂, hq₂⟩ := runs_call_spec (P := P) (S := SM) (i := 1) (V := K + 12)
      (args := [.const 1, .sub (.reg 1) (.const 1)]) (r := [0, q + 1])
      (n := D * t + (max b nM + movedCost K)) (h.move _ _) hpre
      ⟨hG₁, (width_two (K := K) (by omega) (by omega)).trans hW⟩
      (by
        simp only [hargs]
        have := width_two (K := K) (a := 0) (b := q + 1) (by omega) (by omega)
        omega)
      (fun g' v hq => by simp only [hargs] at hq; have := (h.down_post hg hup hq).2; omega)
      (fun v hv => by simpa [write] using (width_two (K := K) (a := 0) (by omega) hv).trans hW)
    simp only [hargs] at hq₂
    obtain ⟨rfl, hv₂⟩ := h.down_post hg hup hq₂
    have hs : (up (get g)).isSome := by simp [hup]
    have hc : code (y g t) ≤ K + 12 := (code_le (hy g hg hs t)).trans (by omega)
    have hdig := hd.runs_call (i := 0) (r := [0, v₂]) (n := D * t + (max b nM + movedCost K))
      ⟨hg, hs⟩ ht ⟨hG g hg t ht, (width_two (K := K) (by omega) (by omega)).trans hW⟩
      ⟨hG g hg t ht, by simpa [write] using (width_two (K := K) hc (by omega)).trans hW⟩
      (by have := width_two (K := K) (a := 0) (b := v₂) (by omega) (by omega); omega)
    refine ⟨_, hr₁ _ _ (.ite_ge (by simp [List.getD_cons_succ, List.getD_cons_zero])
      (.seq (by simpa [write] using hr₂) hdig)), ?_, ?_⟩
    · simp
    · simp [hup]

end Turing.CounterProgram.WithCalls.Digits
