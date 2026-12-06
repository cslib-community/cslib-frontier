/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Balance
meta import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Balance

/-!
# Runtime and zipper tests of `CostedIR.WordRAM.PersistentMap.Balance`

Concrete executable tests for `balanceCode` and `MapAVL.rebuildBalance`:

1. Concrete `#guard` (`Code.eval`) Word-RAM executions of `balanceCode` across balanced,
   left-left single-rotation (`12` words allocated), right-right single-rotation (`12` words
   allocated), left-right double-rotation (`18` words allocated), and right-left double-rotation
   (`18` words allocated) arena states;
2. Concrete pure `#guard` checks on `MapAVL.rebuildBalance` along a multi-step zipper path.
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM

set_option linter.privateModule false
set_option linter.hashCommand false

private def mkBalData (mem : ℕ → ℕ) (hp k v l r : ℕ) : Data 24 :=
  ⟨![hp, 0, 0, 1, k, v, l, r, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

private def readNode6 (d : Data 24) (p : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (d.mem p, d.mem (p + 1), d.mem (p + 2), d.mem (p + 3), d.mem (p + 4), d.mem (p + 5))

/-! ## 1. Concrete `balanceCode.eval` Rotations on Small Arena States -/

-- Balanced arena: `(10 ↦ 100)` at `10`, `(30 ↦ 300)` at `16`, root `(20 ↦ 200)` built at `22`.
private def balMem : ℕ → ℕ
  | 10 => 10 | 11 => 100 | 14 => 1 | 15 => 1
  | 16 => 30 | 17 => 300 | 20 => 1 | 21 => 1
  | _ => 0

#guard (balanceCode.eval 16 0 (mkBalData balMem 22 20 200 10 16)).map
  (fun (d, t) => (decide (t ≤ 168), d.regs 0, d.regs 1, d.regs 2, d.regs 3,
    d.regs 4, d.regs 5, d.regs 6, d.regs 7, readNode6 d (d.regs 1))) ==
  some (true, 28, 22, 0, 1, 20, 200, 10, 16, (20, 200, 10, 16, 2, 3))

-- Left-left single rotation (`balanceSingleCode false`): `l = node(20, 200, node(10, 100), nil)`
-- at `16`, root `(30, 300)`, `r = nil`; rotates to root `20` at `28` with new right leaf at `22`.
private def llMem : ℕ → ℕ
  | 10 => 10 | 11 => 100 | 14 => 1 | 15 => 1
  | 16 => 20 | 17 => 200 | 18 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard (balanceCode.eval 16 0 (mkBalData llMem 22 30 300 16 0)).map
  (fun (d, t) => (decide (t ≤ 168), d.regs 0, d.regs 1,
    readNode6 d (d.regs 1), readNode6 d (d.mem (d.regs 1 + 3)))) ==
  some (true, 34, 28, (20, 200, 10, 22, 2, 3), (30, 300, 0, 0, 1, 1))

-- Right-right single rotation (`balanceSingleCode true`): `l = nil`, root `(10, 100)`,
-- `r = node(20, 200, nil, node(30, 300))` at `16`; rotates to root `20` at `28` with new left
-- leaf at `22`.
private def rrMem : ℕ → ℕ
  | 10 => 30 | 11 => 300 | 14 => 1 | 15 => 1
  | 16 => 20 | 17 => 200 | 19 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard (balanceCode.eval 16 0 (mkBalData rrMem 22 10 100 0 16)).map
  (fun (d, t) => (decide (t ≤ 168), d.regs 0, d.regs 1,
    readNode6 d (d.regs 1), readNode6 d (d.mem (d.regs 1 + 2)))) ==
  some (true, 34, 28, (20, 200, 22, 10, 2, 3), (10, 100, 0, 0, 1, 1))

-- Left-right double rotation (`balanceDoubleCode false`): `l = node(10, 100, nil, node(20, 200))`
-- at `16`, root `(30, 300)`, `r = nil`; rotates to root `20` at `34` with children at `22`, `28`.
private def lrMem : ℕ → ℕ
  | 10 => 20 | 11 => 200 | 14 => 1 | 15 => 1
  | 16 => 10 | 17 => 100 | 19 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard (balanceCode.eval 16 0 (mkBalData lrMem 22 30 300 16 0)).map
  (fun (d, t) => (decide (t ≤ 168), d.regs 0, d.regs 1,
    readNode6 d (d.regs 1), readNode6 d (d.mem (d.regs 1 + 2)),
    readNode6 d (d.mem (d.regs 1 + 3)))) ==
  some (true, 40, 34, (20, 200, 22, 28, 2, 3), (10, 100, 0, 0, 1, 1), (30, 300, 0, 0, 1, 1))

-- Right-left double rotation (`balanceDoubleCode true`): `l = nil`, root `(10, 100)`,
-- `r = node(30, 300, node(20, 200), nil)` at `16`; rotates to root `20` at `34`.
private def rlMem : ℕ → ℕ
  | 10 => 20 | 11 => 200 | 14 => 1 | 15 => 1
  | 16 => 30 | 17 => 300 | 18 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard (balanceCode.eval 16 0 (mkBalData rlMem 22 10 100 0 16)).map
  (fun (d, t) => (decide (t ≤ 168), d.regs 0, d.regs 1,
    readNode6 d (d.regs 1), readNode6 d (d.mem (d.regs 1 + 2)),
    readNode6 d (d.mem (d.regs 1 + 3)))) ==
  some (true, 40, 34, (20, 200, 22, 28, 2, 3), (10, 100, 0, 0, 1, 1), (30, 300, 0, 0, 1, 1))

/-! ## 2. Pure `MapAVL.rebuildBalance` Along a Zipper Path -/

#guard
  let leaf20 : MapAVL ℕ ℕ := .node (20, 200) 1 .nil .nil
  let frame10 : MapAVL.ZipperFrame ℕ ℕ := ⟨10, 100, true, .nil⟩
  let frame30 : MapAVL.ZipperFrame ℕ ℕ := ⟨30, 300, false, .nil⟩
  let res := MapAVL.rebuildBalance [frame10, frame30] leaf20
  (res.toList, res.cachedHeight, res.numNodes) == ([(10, 100), (20, 200), (30, 300)], 2, 3)
