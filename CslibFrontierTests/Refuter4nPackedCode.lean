/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedDispatchCode
meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedDispatchCode

/-!
# Tests for the Word-RAM code of the packed state of the `4n - 9d` refuter

Targeted `Code.eval` boundary witnesses and strict-module client checks for the packed Word-RAM
programs whose general execution theorems are proved in `PackedCode`–`PackedDispatchCode`:

* `substPass` and `gatePass` on a non-empty window and the empty window, checking rows,
  instruction bounds, register frame and memory frame.
* `substStateCode`, `addPairCode`, `restrictCode` and `findAffineRepCode` on empty-table /
  empty-pairs boundaries and multi-pair filtering.
* `stepCode` across all `11` step tags (`0..10`, including tags `2` and `7` not exercised by
  `Refuter4nRunCode`) on state-changing witnesses plus a tag `> 10` fallback check.
* Strict-module client `example`s applying `exec_stepCode` and `Rep.exec_stepCode`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nPackedCode

open Cslib.WordRAM Cslib.Algorithms.WordRAM.Refuter4n

/-- Arguments of the pass in their registers, junk in the others. -/
def regs₀ (a m v u : ℕ) (i : Fin 32) : ℕ :=
  if i = Reg.passBase then a else if i = Reg.passLen then m else if i = Reg.passVar then v
  else if i = Reg.passWord then u else 1000 + 17 * i.val

/-- The rows `W` at `a`, junk elsewhere. -/
def mem₀ (a : ℕ) (W : List ℕ) (c : ℕ) : ℕ :=
  if a ≤ c ∧ c < a + W.length then W.getD (c - a) 0 else 7 * c + 3

/-- Run `substPass` at width `w` and check rows, instruction count, registers and frame. -/
def okPass (w a v u : ℕ) (W : List ℕ) : Bool :=
  let x : Data 32 := ⟨regs₀ a W.length v u, mem₀ a W⟩
  match substPass.eval w (W.length + 1) x with
  | some (y, t) =>
    t ≤ 14 * W.length + 9 &&
      (List.range W.length).all (fun j => y.mem (a + j) == substWord v u (W.getD j 0)) &&
      (List.finRange 32).all (fun i => i.val < 14 || y.regs i == x.regs i) &&
      [0, a - 1, a + W.length, a + W.length + 7].all fun c =>
        (a ≤ c && c < a + W.length) || y.mem c == x.mem c
  | none => false

#guard okPass 16 40 2 0b100101 [0b000100, 0b010011, 0b111111, 0, 0b100000]
#guard okPass 16 12 3 0b001000 []

/-- Arguments of the gate pass in their registers, junk in the others. -/
def gregs (G m v la ln : ℕ) (i : Fin 32) : ℕ :=
  if i = Reg.passBase then G else if i = Reg.passLen then m else if i = Reg.passVar then v
  else if i = Reg.argB then la else if i = Reg.argC then ln else 700 + 11 * i.val

/-- The gate rows `R` at `G`, junk elsewhere. -/
def gmem (G : ℕ) (R : List GateRow) (c : ℕ) : ℕ :=
  if G ≤ c ∧ c < G + 3 * R.length then
    let r := R.getD ((c - G) / 3) ⟨0, 0, 0⟩
    match (c - G) % 3 with
    | 0 => r.tt
    | 1 => r.left
    | _ => r.right
  else 5 * c + 2

/-- Run `gatePass` at width `16` and check rows, instruction count, registers and frame. -/
def okGate (G v la ln : ℕ) (R : List GateRow) : Bool :=
  let x : Data 32 := ⟨gregs G R.length v la ln, gmem G R⟩
  match gatePass.eval 16 (R.length + 1) x with
  | some (y, t) =>
    t ≤ 37 * R.length + 7 &&
      (List.range R.length).all (fun J =>
        let r := substRow v la ln (R.getD J ⟨0, 0, 0⟩)
        y.mem (G + 3 * J) == r.tt && y.mem (G + 3 * J + 1) == r.left &&
          y.mem (G + 3 * J + 2) == r.right) &&
      (List.finRange 32).all (fun i => i.val < 14 || y.regs i == x.regs i) &&
      [0, G - 1, G + 3 * R.length, G + 3 * R.length + 7].all fun c =>
        (G ≤ c && c < G + 3 * R.length) || y.mem c == x.mem c
  | none => false

#guard okGate 20 3 4 1 [⟨0b1000, 5, 4⟩, ⟨0b0110, 2, 5⟩, ⟨0b1110, 5, 5⟩, ⟨0b0001, 0, 1⟩]
#guard okGate 7 1 0 1 []

/-- The memory image of `P` at `b`, junk elsewhere. -/
def imageMem (b N E n : ℕ) (P : PackedState) (c : ℕ) : ℕ :=
  let Q := b + 5 + 3 * N
  if c < b then 9 * c + 1
  else if c = b then P.params else if c = b + 1 then P.aux else if c = b + 2 then P.gates
  else if c = b + 3 then P.out else if c = b + 4 then P.pairs.length
  else if c < Q then
    let r := P.gateRows.getD ((c - (b + 5)) / 3) ⟨0, 0, 0⟩
    match (c - (b + 5)) % 3 with
    | 0 => r.tt
    | 1 => r.left
    | _ => r.right
  else if c < Q + E then P.eqnRows.getD (c - Q) 0
  else if c < Q + E + n then P.phiRows.getD (c - (Q + E)) 0
  else if c < Q + E + n + 2 * P.pairs.length then
    let pr := P.pairs.getD ((c - (Q + E + n)) / 2) (0, 0)
    if (c - (Q + E + n)) % 2 = 0 then pr.1 else pr.2
  else 9 * c + 1

/-- `mem` holds the image of `P` at `b`. -/
def isImage (b N E n : ℕ) (P : PackedState) (mem : ℕ → ℕ) : Bool :=
  let Q := b + 5 + 3 * N
  mem b == P.params && mem (b + 1) == P.aux && mem (b + 2) == P.gates && mem (b + 3) == P.out &&
    mem (b + 4) == P.pairs.length &&
    (List.range N).all (fun J =>
      let r := P.gateRows.getD J ⟨0, 0, 0⟩
      mem (b + 5 + 3 * J) == r.tt && mem (b + 5 + 3 * J + 1) == r.left &&
        mem (b + 5 + 3 * J + 2) == r.right) &&
    (List.range E).all (fun e => mem (Q + e) == P.eqnRows.getD e 0) &&
    (List.range n).all (fun i => mem (Q + E + i) == P.phiRows.getD i 0) &&
    (List.range P.pairs.length).all fun j =>
      mem (Q + E + n + 2 * j) == (P.pairs.getD j (0, 0)).1 &&
        mem (Q + E + n + 2 * j + 1) == (P.pairs.getD j (0, 0)).2

/-- A small packed state: `4` names, `3` equation words, `2` parameter rows, one pair. -/
def P₀ : PackedState where
  params := 0b0011
  aux := 0b0100
  gates := 0b1000
  gateRows := [⟨8, 5, 4⟩, ⟨6, 2, 3⟩, ⟨14, 0, 5⟩, ⟨1, 3, 3⟩]
  eqnRows := [0b100011, 0b101100, 0]
  out := 7
  pairs := [(4, 7)]
  phiRows := [0b00011, 0b10100]

/-- `P₀` with four pair records. -/
def P₂ : PackedState := { P₀ with pairs := [(4, 7), (1, 9), (6, 2), (0, 0)] }

/-- `P₀` with the alive equation `x₀ + x₂ = 0`, so auxiliary name `2` follows parameter `0`. -/
def P₃ : PackedState := { P₀ with eqnRows := [0b100101, 0b101100, 0] }

/-- `P₀` with every name a parameter, pairing `2` (bias `0`) with `3` (bias `1`). -/
def P₆ : PackedState := { P₀ with params := 0b1111 }

/-- Registers for state operations on the image of `P` at `b = 10`, `N = 4`, `E = 3`, `n = 2`. -/
def opRegs (v la ln e p q : ℕ) (i : Fin 32) : ℕ :=
  if i = Reg.base then 10 else if i = Reg.argN then 4 else if i = Reg.numE then 3
  else if i = Reg.numIn then 2 else if i = Reg.passVar then v else if i = Reg.argB then la
  else if i = Reg.argC then ln else if i = Reg.eqnIdx then e else if i = Reg.pairFst then p
  else if i = Reg.pairSnd then q else if i = Reg.passWord then 0b10110 else if i = Reg.argQ then p
  else 400 + i.val

/-- The four layout registers kept by step programs. -/
def layoutRegs : List (Fin 32) := [Reg.base, Reg.argN, Reg.numE, Reg.numIn]

/-- Run `code` on the image of `P` at `b = 10` (`N = 4`, `E`, `n = 2`) and check output image,
instruction count, register frame and memory frame. -/
def okRunE (E : ℕ) (code : Code .standard 32) (f : ℕ) (regs : Fin 32 → ℕ) (P : PackedState)
    (T : ℕ) (P' : PackedState) (changed : Fin 32 → Bool) (touched : ℕ → Bool) : Bool :=
  let x : Data 32 := ⟨regs, imageMem 10 4 E 2 P⟩
  match code.eval 16 f x with
  | some (y, t) =>
    t ≤ T && isImage 10 4 E 2 P' y.mem &&
      (List.finRange 32).all (fun i => i.val < 14 || changed i || y.regs i == x.regs i) &&
      [0, 9, 51, 69].all fun c => touched c || y.mem c == x.mem c
  | none => false

-- Empty equation table (`E = 0`) boundary for `substStateCode`, plus negative image witness.
#guard isImage 10 4 3 2 P₀ (imageMem 10 4 3 2 P₀) &&
  !isImage 10 4 3 2 (P₀.subst 4 1 0 1) (imageMem 10 4 3 2 P₀)
#guard okRunE 0 substStateCode 5
  (fun i => if i = Reg.numE then 0 else opRegs 1 3 1 0 0 0 i)
  { P₀ with eqnRows := [] } (37 * 4 + 49) ({ P₀ with eqnRows := [] }.subst 4 1 3 1)
  [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argD].contains
  fun c => c == 13 || (15 ≤ c && c < 27)

-- Empty-pairs and multi-pair boundaries for `addPairCode` and `restrictCode`.
#guard okRunE 3 addPairCode 5 (opRegs 0 0 0 0 5 9) { P₀ with pairs := [] } 18
  ({ P₀ with pairs := [] }.addPair (5, 9)) (fun _ => false) (fun c => c == 14 || c == 32 || c == 33)
#guard okRunE 3 restrictCode 5 (opRegs 2 1 0 0 0 0) P₂ (37 * 4 + 14 * 3 + 14 * 2 + 20 * 4 + 93)
  (P₂.restrictAvoid 4 2 1 0)
  [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argD].contains
  fun c => 10 ≤ c && c < 40

-- `findAffineRepCode` on empty equation table (`E = 0`) and `pFindAffineRep` witness on `P₃`.
def okFar (E : ℕ) (P : PackedState) (a : ℕ) : Bool :=
  let x : Data 32 := ⟨fun i => if i = Reg.numE then E else opRegs 0 0 0 0 a 0 i,
    imageMem 10 4 E 2 P⟩
  match findAffineRepCode.eval 16 50 x with
  | some (z, t) =>
    t ≤ findAffineRepTime 4 E && z.regs Reg.tmp₁ == (pFindAffineRep 4 E a P).1.toNat &&
      z.regs Reg.tmp₂ == (pFindAffineRep 4 E a P).2 && z.regs Reg.argC == 4 &&
      (List.finRange 32).all (fun i => i.val < 14 || [Reg.argC, Reg.tmp₁, Reg.tmp₂].contains i ||
        z.regs i == x.regs i) &&
      [0, 9, 36 + E, 42 + 2 * E, 69].all fun c =>
        (37 + E ≤ c && c < 42 + 2 * E) || z.mem c == x.mem c
  | none => false

#guard okFar 0 { P₀ with eqnRows := [] } 2 && pFindAffineRep 4 3 2 P₃ == (false, 1)

section Dispatch

open Cslib.Circuits.Boolean.AffineDisperser4n

/-- The tag and two argument registers of step `c` (`StepRegs`). -/
def tagArgs : StepChoice → ℕ × ℕ × ℕ
  | .deleteConstantGate J => (0, J, 77)
  | .deleteDeadGate J => (1, J, 78)
  | .deleteShortEqn e => (2, e, 79)
  | .deleteUnitParam x e => (3, x, e)
  | .moveAffine J => (4, J, 80)
  | .degeneratePair p => (5, p, 81)
  | .partnersShareChild p => (6, p, 82)
  | .pairInSystem p => (7, p, 83)
  | .andOnPair G p => (8, G, p)
  | .swapAuxIn G => (9, G, 84)
  | .pairCreation G => (10, G, 85)

/-- Run `stepCode` with tag `t` and arguments of `c` on the image of `P` at `b = 10`. -/
def okDispatchTag (t : ℕ) (P : PackedState) (c : StepChoice) : Bool :=
  okRunE 3 stepCode 50 (fun i => if i = Reg.argA then t
      else if i = Reg.passVar then (tagArgs c).2.1 else if i = Reg.argQ then (tagArgs c).2.2
      else opRegs 0 91 92 93 94 95 i) P (stepTime 4 3 2 P.pairs.length c) (pApplyStep 4 3 P c)
    (!layoutRegs.contains ·) fun a => 10 ≤ a && a < 51

/-- One state-changing witness per step tag `0..10`. -/
def tagWitnesses : List (PackedState × StepChoice) :=
  [({ P₃ with gates := 0b1111 }, .deleteConstantGate 2),
   (P₃, .deleteDeadGate 3),
   (P₀, .deleteShortEqn 0),
   (P₃, .deleteUnitParam 0 0),
   ({ P₂ with params := 0b1111, gates := 0b1111 }, .moveAffine 1),
   ({ P₆ with gates := 1 }, .degeneratePair 2),
   ({ P₆ with gates := 1 }, .partnersShareChild 2),
   ({ P₆ with gates := 4 }, .pairInSystem 2),
   ({ P₆ with gates := 0b1110, eqnRows := [0b100011, 0b101000, 0], pairs := [(2, 6), (0, 4)] },
     .andOnPair 1 1),
   (P₃, .swapAuxIn 0),
   ({ P₀ with gates := 15 }, .pairCreation 1)]

-- Every tag `0..10` is covered, changes state non-trivially, and matches `stepCode`; tag `> 10`
-- falls back to pair creation.
#guard tagWitnesses.map (fun w => (tagArgs w.2).1) == List.range 11
#guard tagWitnesses.all fun w => pApplyStep 4 3 w.1 w.2 != w.1 &&
  okDispatchTag (tagArgs w.2).1 w.1 w.2
#guard okDispatchTag 11 { P₀ with gates := 15 } (.pairCreation 1)

/-- Strict-module client: one step from the width-free bounds within `stepTimeBound`. -/
example {w b N E n : ℕ} {P : PackedState} {c : StepChoice} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hr : StepRegs x.regs c) (hc : StepArgsOK N E P c)
    (hw : N + 2 ≤ w) (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 11))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) (hk : P.pairs.length ≤ N) :
    ∃ y, ExecWithin w stepCode x y (stepTimeBound N E n N) ∧
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P c) y.mem ∧ y.regs Reg.base = b := by
  obtain ⟨y, hy, hI', hb', -⟩ := exec_stepCode x hb hN hE hn hr hc hw (haddr.of_le (by omega))
    (haddr.of_le (by omega)) hI hP hk
  exact ⟨y, hy.mono ((stepTime_le N E n _ c).trans (stepTimeBound_mono N E n hk)), hI', hb'⟩

/-- Strict-module client: one refuter step on the image of a represented state. -/
example {n w b N E G p : ℕ} {f : _}
    {S : Cslib.Circuits.Boolean.AffineDisperser4n.State n} {P : PackedState} (x : Data 32)
    (hR : Rep N E P S) (hS : S.Valid f) (hch : chooseStep? S = some (.andOnPair G p))
    (hfresh : S.freshEqn < E) (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N)
    (hE : x.regs Reg.numE = E) (hn : x.regs Reg.numIn = n) (ht : x.regs Reg.argA = 8)
    (hG : x.regs Reg.passVar = G) (hp : x.regs Reg.argQ = p) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hspill : Fits w (Layout.top ⟨b, N, E, n⟩ + 11)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) :
    ∃ y P', ExecWithin w stepCode x y (andOnPairTime N E n P.pairs.length + 29) ∧
      Stored ⟨b, N, E, n⟩ P' y.mem ∧ Rep N E P' (applyStep S (.andOnPair G p)) := by
  obtain ⟨y, P', hy, hI', hR', -⟩ := hR.exec_stepCode x hS hch hfresh hb hN hE hn ⟨ht, hG, hp⟩
    hw haddr hspill hI
  exact ⟨y, P', hy, hI', hR'⟩

end Dispatch

end CslibFrontierTests.Refuter4nPackedCode
