/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Writable
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite positions for a fixed number of tape steps

A transition sees only the state and the bits under the heads. One trit per tape and
coordinate specifies the displacement, so diagonal motion is allowed. All heads begin
at the origin. This reduction bounds the coordinates without restricting the tapes.

## Main results

* `Heads.run_bounded` identifies the decoded state and every tape cell with the direct
  run on the full integer lattice.
* `Controller.card` counts all possible bounded controllers, including unreachable ones.
-/

public section

namespace Cslib.TapePacket

/-- The state and head positions, with coordinates in `X`. -/
structure Controller (ι : Type) (d : ℕ) (Q X : Type) where
  /-- Internal state. -/
  control : Q
  /-- One coordinate vector for each tape. -/
  head : ι → Fin d → X

/-- A transition table for simultaneous binary tape operations. All outputs depend on
the old state and the complete vector of scanned bits. -/
structure Heads (ι : Type) (d : ℕ) (Q : Type) where
  /-- Next internal state. -/
  next : Q → (ι → Bool) → Q
  /-- Bits written at the departure sites. -/
  write : Q → (ι → Bool) → ι → Bool
  /-- A trit of value `0`, `1` or `2` gives displacement `-1`, `0` or `1`. -/
  move : Q → (ι → Bool) → ι → Fin d → Fin 3

variable {ι Q : Type} {d T : ℕ}

namespace Controller

noncomputable instance {X : Type} [Fintype ι] [Fintype Q] [Fintype X] :
    Fintype (Controller ι d Q X) :=
  open Classical in
  Fintype.ofEquiv (Q × (ι → Fin d → X))
    ⟨fun p => ⟨p.1, p.2⟩, fun c => (c.control, c.head), fun _ => rfl, fun _ => rfl⟩

/-- The exact controller count for a box of radius `T`. -/
theorem card (ι : Type) (d : ℕ) (Q : Type) [Fintype ι] [Fintype Q] (T : ℕ) :
    Fintype.card (Controller ι d Q (Fin (2 * T + 1))) =
      Fintype.card Q * (2 * T + 1) ^ (d * Fintype.card ι) := by
  classical
  rw [Fintype.ofEquiv_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.pow_mul]

/-- The center of the box represents zero in each coordinate. -/
@[expose] def initial (T : ℕ) (q : Q) : Controller ι d Q (Fin (2 * T + 1)) :=
  ⟨q, fun _ _ => ⟨T, by omega⟩⟩

/-- Translate coordinates back to the signed lattice. -/
@[expose] def decode (c : Controller ι d Q (Fin (2 * T + 1))) : Controller ι d Q ℤ :=
  ⟨c.control, fun i j => ((c.head i j).val : ℤ) - T⟩

end Controller

namespace Heads

variable (M : Heads ι d Q)

/-- Direct motion on the integer lattice. -/
@[expose] def unbounded : Machine ι d (Controller ι d Q ℤ) where
  pos := Controller.head
  next c a := ⟨M.next c.control a, fun i j =>
    c.head i j + ((M.move c.control a i j).val : ℤ) - 1⟩
  write c := M.write c.control
  unit c a i j := by
    have := (M.move c.control a i j).isLt
    dsimp only
    omega

private def shift (x : Fin (2 * T + 1)) (u : Fin 3) : Fin (2 * T + 1) :=
  ⟨min (2 * T) (x.val + u.val - 1), by omega⟩

/-- Motion clipped at the faces of the radius-`T` box. The tape is still indexed by
signed coordinates, including for the transition landing on a face. -/
def bounded (T : ℕ) : Machine ι d (Controller ι d Q (Fin (2 * T + 1))) where
  pos c := c.decode.head
  next c a := ⟨M.next c.control a, fun i j => shift (c.head i j) (M.move c.control a i j)⟩
  write c := M.write c.control
  unit c a i j := by
    dsimp only [Controller.decode, shift]
    have := (M.move c.control a i j).isLt
    have := (c.head i j).isLt
    omega

private theorem step_interior (s : Snapshot ι d (Controller ι d Q (Fin (2 * T + 1))))
    (h : ∀ i j, (s.state.decode.head i j).natAbs < T) :
    let a := (M.bounded T).step s
    Snapshot.mk a.state.decode a.tape = M.unbounded.step ⟨s.state.decode, s.tape⟩ := by
  have he (a : ι → Bool) :
      ((M.bounded T).next s.state a).decode = M.unbounded.next s.state.decode a := by
    apply congrArg (Controller.mk (M.next s.state.control a))
    funext i j
    have := h i j
    have := (M.move s.state.control a i j).isLt
    dsimp only [bounded, Controller.decode, unbounded, shift] at *
    omega
  dsimp only [Machine.step]
  rw [he]
  rfl

/-- Up to the supplied cap, clipping head positions preserves the full execution.
In particular this includes a run whose final step lands exactly on a face. -/
theorem run_bounded (T : ℕ) (q : Q) (tape : ι → (Fin d → ℤ) → Bool) :
    let a := (M.bounded T).step^[T] ⟨Controller.initial T q, tape⟩
    Snapshot.mk a.state.decode a.tape = M.unbounded.step^[T] ⟨⟨q, fun _ _ => 0⟩, tape⟩ := by
  let s := Snapshot.mk (Controller.initial (ι := ι) (d := d) T q) tape
  have aux (n : ℕ) (hn : n ≤ T) :
      let a := (M.bounded T).step^[n] s
      (∀ i j, (a.state.decode.head i j).natAbs ≤ n) ∧
        Snapshot.mk a.state.decode a.tape =
          M.unbounded.step^[n] ⟨⟨q, fun _ _ => 0⟩, tape⟩ := by
    induction n with
    | zero => simp [s, Controller.initial, Controller.decode]
    | succ n ih =>
      obtain ⟨hpos, he⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      constructor
      · intro i j
        have := hpos i j
        have := (M.bounded T).unit ((M.bounded T).step^[n] s).state
          (fun i => ((M.bounded T).step^[n] s).tape i
            (((M.bounded T).step^[n] s).state.decode.head i)) i j
        dsimp only [Machine.step, bounded] at *
        omega
      · exact (M.step_interior _ fun i j => (hpos i j).trans_lt hn).trans
          (congrArg M.unbounded.step he)
  exact (aux T le_rfl).2

-- The two departure bits are exchanged while the heads move to opposite faces.
private example :
    let M : Heads Bool 1 Unit :=
      ⟨fun q _ => q, fun _ a i => a (!i), fun _ _ i _ => if i then 2 else 0⟩
    let s := (M.bounded 1).step ⟨Controller.initial 1 (), fun i _ => i⟩
    s.state.decode.head false 0 = -1 ∧ s.state.decode.head true 0 = 1 ∧
      s.tape false (fun _ => 0) = true ∧ s.tape true (fun _ => 0) = false ∧
      s.tape false (fun _ => -1) = false := by decide

end Heads

end Cslib.TapePacket
