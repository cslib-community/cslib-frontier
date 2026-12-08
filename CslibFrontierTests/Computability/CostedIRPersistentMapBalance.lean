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
2. Concrete pure `#guard` checks on `MapAVL.rebuildBalance` along a multi-step zipper path and a
   proof-level non-vacuity `example` instantiating `MapAVL.ZipperValid` and
   `MapAVL.rebuildBalance_spec` on that same 2-frame zipper path.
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

private abbrev balS : SortInterp Empty :=
  { den := Empty.elim, words := fun b => b.elim }

private abbrev balO : OpSig Empty :=
  { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }

private abbrev balOI : OpsInterp balS balO :=
  { eval := fun o => o.elim }

/-- Non-vacuity witness for `MapAVL.ZipperValid` and `MapAVL.rebuildBalance_spec` on the concrete
2-frame left-right zipper path above. -/
example :
    let eqE := (MapKeyOrd.nat balO).eqE
    let ltE := (MapKeyOrd.nat balO).ltE
    let origRoot : MapAVL (Ty.nat.denote balS) (Ty.nat.denote balS) :=
      .node (30, 300) 2 (.node (10, 100) 1 .nil .nil) .nil
    let frame10 : MapAVL.ZipperFrame (Ty.nat.denote balS) (Ty.nat.denote balS) :=
      ⟨10, 100, true, .nil⟩
    let frame30 : MapAVL.ZipperFrame (Ty.nat.denote balS) (Ty.nat.denote balS) :=
      ⟨30, 300, false, .nil⟩
    let leaf20 : MapAVL (Ty.nat.denote balS) (Ty.nat.denote balS) :=
      .node (20, 200) 1 .nil .nil
    MapAVL.ZipperValid balOI ltE 20 [frame10, frame30] .nil origRoot ∧
      let res := MapAVL.rebuildBalance [frame10, frame30] leaf20
      MapAVL.Valid balOI ltE res ∧ res.numNodes = origRoot.numNodes + 1 ∧
        MapEquiv balOI eqE res.toList (mSetVal balOI 4 eqE origRoot.toList 20 200) := by
  intro eqE ltE origRoot frame10 frame30 leaf20
  have hp1 : MapAVL.Valid (v := .nat) balOI ltE (AVLTree.mkNodeAt true (10, 100) .nil .nil) :=
    ⟨⟨trivial, trivial, by simp, by simp⟩, ⟨rfl, trivial, trivial⟩,
      ⟨by simp, by simp, trivial, trivial⟩⟩
  have horig : MapAVL.Valid (v := .nat) balOI ltE origRoot := by
    refine ⟨⟨hp1.1, trivial, ?_, by simp⟩, ⟨rfl, hp1.2.1, trivial⟩,
      ⟨by simp, by simp, hp1.2.2, trivial⟩⟩
    simp [MapAVL.toList_node, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hz : MapAVL.ZipperValid balOI ltE 20 [frame10, frame30] .nil origRoot := by
    refine ⟨hp1, ?_, horig, ?_, rfl⟩ <;>
      simp [frame10, frame30, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hnewV : MapAVL.Valid (v := .nat) balOI ltE leaf20 :=
    ⟨⟨trivial, trivial, by simp, by simp⟩, ⟨rfl, trivial, trivial⟩,
      ⟨by simp, by simp, trivial, trivial⟩⟩
  have hget : ∀ x, leaf20.get balOI eqE ltE x =
      if eqE.eval balOI (.cons x (.cons 20 .nil)) then some 200
      else MapAVL.get balOI eqE ltE x .nil := fun x => by
    by_cases hx : x = 20
    · simp [leaf20, MapAVL.get, eqE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hx]
    · simp [leaf20, MapAVL.get, eqE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hx,
        Ne.symm hx]
  exact ⟨hz, MapAVL.rebuildBalance_spec (LawfulMapOrd.nat balOI) (cap := 4) (δ := 1) 20 200
    hz horig.1 (by simp [origRoot, AVLTree.numNodes_node]) hnewV
    (by simp [leaf20, AVLTree.numNodes_node]) (by simp [leaf20]) (by simp [leaf20]) hget
    (Or.inr (by simp [origRoot, AVLTree.numNodes_node]))⟩
