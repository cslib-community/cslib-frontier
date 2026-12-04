/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get

/-!
# Tests of `CostedIR.WordRAM.PersistentMap.{AVL, Get}` through their public interface

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples verify:

1. Computed `MapAVL.get` hit/miss results on a 6-node balanced tree and a boundary counterexample
   showing `MapAVL.get` disagrees with `mapLookup` when `MapAVL.Ordered` fails;
2. `ValRep (.map 3 .nat .nat)` via `MapAVL.Rep.to_valRep`, together with `mGet_execWithin` (hit
   and miss) and `PrefixFrame` on a balanced 3-node `MapAVL.Rep`;
3. Concrete `Code.eval` + `ExecWithin.of_eval` checks of `mGetCode` on empty, singleton, and
   multi-node arenas (both hit and miss);
4. An opaque two-valued base sort (`Bool` under `.base ()`) with a custom `LawfulMapOrd` and
   `OrdRealization`, exercising `mGet_execWithin` for both hit and miss.
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM

set_option linter.privateModule false

private def natOrdRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {w : ℕ} (BRep : BaseRepr S w) :
    OrdRealization OI BRep (MapKeyOrd.nat O).eqE (MapKeyOrd.nat O).ltE 5 where
  lhsReg := 0
  rhsReg := 1
  resReg := 2
  hpReg := 3
  oneReg := 4
  inputs_nodup := by decide
  eqTime := 3
  ltTime := 3
  eqSpace := 0
  ltSpace := 0
  eqCode := Code.branch (.eq 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
  ltCode := Code.branch (.lt 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
  eq_isRandFree := ⟨trivial, trivial⟩
  lt_isRandFree := ⟨trivial, trivial⟩
  eq_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
  lt_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
  eq_exec x a b _ _ hone _ _ _ haRep hbRep _ := by
    have ha : x.regs 0 = a := haRep.1
    have hb : x.regs 1 = b := hbRep.1
    by_cases hab : a = b
    · refine ⟨x.set 2 (x.regs 4), ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_pos (by simp [Cond.Holds, ha, hb, hab]) Exec.copy).within).mono
          (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab, hone]
    · refine ⟨x.set 2 0, ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_neg (by simp [Cond.Holds, ha, hb, hab])
          (Exec.const (fits_zero w))).within).mono (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab]
  lt_exec x a b _ _ hone _ _ _ haRep hbRep _ := by
    have ha : x.regs 0 = a := haRep.1
    have hb : x.regs 1 = b := hbRep.1
    by_cases hab : a < b
    · refine ⟨x.set 2 (x.regs 4), ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_pos (by simp [Cond.Holds, ha, hb, hab]) Exec.copy).within).mono
          (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab, hone]
    · refine ⟨x.set 2 0, ?_, PrefixFrame.refl le_rfl, le_rfl, ?_⟩
      · exact ((Exec.branch_neg (by simp [Cond.Holds, ha, hb, hab])
          (Exec.const (fits_zero w))).within).mono (by omega)
      · simp [Data.set_regs, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, hab]

/-! ## 1. Computed `MapAVL.get` Evaluation and Unordered Boundary Counterexample -/

/-- Computed `MapAVL.get` hit (`12 ↦ some 120`) and miss (`99 ↦ none`) on a 6-node balanced tree,
together with an unordered tree `tBad` on which `get` misses key `20` while `mapLookup` finds
`some 200`, demonstrating that `Ordered` is necessary for `Ordered.get_eq_mapLookup`. -/
example :
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let eqE := (MapKeyOrd.nat O₀).eqE
    let ltE := (MapKeyOrd.nat O₀).ltE
    let leaf (k v : ℕ) : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) := .node (k, v) 1 .nil .nil
    let t : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) :=
      .node (15, 150) 3 (.node (10, 100) 2 (leaf 5 50) (leaf 12 120))
        (.node (20, 200) 2 .nil (leaf 30 300))
    let tBad : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) :=
      .node (10, 100) 2 (leaf 20 200) .nil
    t.get OI₀ eqE ltE 12 = some 120 ∧
      t.get OI₀ eqE ltE 99 = none ∧
      ¬tBad.Ordered OI₀ ltE ∧
      tBad.get OI₀ eqE ltE 20 = none ∧
      mapLookup (v := .nat) OI₀ eqE tBad.toList 20 = some 200 := by
  intro O₀ S₀ OI₀ eqE ltE leaf t tBad
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · intro h
    simp [tBad, leaf, MapAVL.Ordered, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get] at h
  · simp [tBad, leaf, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]

/-! ## 2. Multi-Node Balanced `MapAVL.Rep`, `ValRep (.map)`, and `mGet_execWithin` -/

/-- Verify `ValRep (.map 3 .nat .nat)` at address `22` via `MapAVL.Rep.to_valRep` and execute
`mGet_execWithin` on the 3-node balanced arena (`5 ↦ 50`, `10 ↦ 100`, `20 ↦ 200`) for both a hit
(`5 ↦ some 50`) and a miss (`15 ↦ none`), confirming `PrefixFrame`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 16 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let R := natOrdRealization OI₀ BRep
    let mem₀ : ℕ → ℕ := fun a => match a with
      | 10 => 5 | 11 => 50 | 14 => 1 | 15 => 1
      | 16 => 20 | 17 => 200 | 20 => 1 | 21 => 1
      | 22 => 10 | 23 => 100 | 24 => 10 | 25 => 16 | 26 => 2 | 27 => 3
      | _ => 0
    ValRep BRep 28 mem₀ (.map 3 .nat .nat) [(5, 50), (10, 100), (20, 200)] 22 ∧
      ∃ (yHit yMiss : Data 16),
        ExecWithin 16 (mGetCode R) ⟨![28, 0, 22, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
          yHit (mGetTimeBudget 3 R.eqTime R.ltTime) ∧
        PrefixFrame 28 28 (yHit.regs 0) mem₀ yHit.mem ∧
        ValRep BRep (yHit.regs (mGetHpReg 5)) yHit.mem (.opt .nat) (some 50)
          (yHit.regs (mGetResReg 5)) ∧
        ExecWithin 16 (mGetCode R) ⟨![28, 0, 22, 15, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
          yMiss (mGetTimeBudget 3 R.eqTime R.ltTime) ∧
        ValRep BRep (yMiss.regs (mGetHpReg 5)) yMiss.mem (.opt .nat) none
          (yMiss.regs (mGetResReg 5)) := by
  intro S₀ O₀ OI₀ BRep R mem₀
  let eqE := (MapKeyOrd.nat O₀).eqE
  let ltE := (MapKeyOrd.nat O₀).ltE
  let hord : LawfulMapOrd OI₀ eqE ltE := LawfulMapOrd.nat OI₀
  let tL : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) := .node (5, 50) 1 .nil .nil
  let tR : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) := .node (20, 200) 1 .nil .nil
  let t₃ : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) := .node (10, 100) 2 tL tR
  have htL : MapAVL.Rep 16 28 mem₀ (ValRep BRep 28 mem₀ .nat) (ValRep BRep 28 mem₀ .nat) tL 10 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have htR : MapAVL.Rep 16 28 mem₀ (ValRep BRep 28 mem₀ .nat) (ValRep BRep 28 mem₀ .nat) tR 16 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have ht₃Rep : MapAVL.Rep 16 28 mem₀ (ValRep BRep 28 mem₀ .nat) (ValRep BRep 28 mem₀ .nat)
      t₃ 22 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ htL htR
  have ht₃V : t₃.Valid OI₀ ltE := ⟨by
    simp [t₃, tL, tR, MapAVL.Ordered, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get],
    by simp [t₃, tL, tR, AVLTree.HeightConsistent], by simp [t₃, tL, tR, AVLTree.Balanced]⟩
  have ht₃List : t₃.toList = [(5, 50), (10, 100), (20, 200)] := rfl
  have hval : ValRep BRep 28 mem₀ (.map 3 .nat .nat) [(5, 50), (10, 100), (20, 200)] 22 :=
    ht₃List ▸ ht₃Rep.to_valRep hord ht₃V.1 (by decide)
  have ht₃Keys : ∀ p ∈ t₃.toList, (Ty.nat).Fits S₀ 8 p.1 := fun p hp => by
    simp only [t₃, tL, tR, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> change RAM.bitLength _ ≤ 8 <;> decide
  have hlog : RAM.bitLength 3 = 2 := by decide
  have hSp : Fits 16 (28 + mGetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    simp only [mGetSpaceBudget, R, natOrdRealization, hlog]; decide
  obtain ⟨yHit, hyHit, hextHit, -, hOptHit⟩ := mGet_execWithin (cap := 3) (W := 8) (v := .nat)
    R hord 5 ht₃V (by decide) ⟨![28, 0, 22, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by change RAM.bitLength 5 ≤ 8; decide) ht₃Keys hSp
    ⟨rfl, by decide⟩ ht₃Rep
  obtain ⟨yMiss, hyMiss, -, -, hOptMiss⟩ := mGet_execWithin (cap := 3) (W := 8) (v := .nat)
    R hord 15 ht₃V (by decide) ⟨![28, 0, 22, 15, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by change RAM.bitLength 15 ≤ 8; decide) ht₃Keys hSp
    ⟨rfl, by decide⟩ ht₃Rep
  have hlHit : mapLookup (v := .nat) OI₀ eqE t₃.toList 5 = some 50 := by
    simp [t₃, tL, tR, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hlMiss : mapLookup (v := .nat) OI₀ eqE t₃.toList 15 = none := by
    simp [t₃, tL, tR, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨hval, yHit, yMiss, hyHit, hextHit, hlHit ▸ hOptHit, hyMiss, hlMiss ▸ hOptMiss⟩

/-! ## 3. Concrete `Code.eval` + `ExecWithin.of_eval` on Empty, Singleton, and Multi-Node Trees -/

/-- Direct concrete evaluation via `ExecWithin.of_eval` for `mGetCode` on an empty root (`root = 0`)
and a singleton node (`20 ↦ 200` at address `16`, hit). -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 16 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let R := natOrdRealization OI₀ BRep
    let mem₀ : ℕ → ℕ := fun a => match a with
      | 16 => 20 | 17 => 200 | 20 => 1 | 21 => 1 | _ => 0
    let xEmpty : Data 16 := ⟨![28, 0, 0, 20, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    let xSingle : Data 16 := ⟨![28, 0, 16, 20, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (∃ y₀, ExecWithin 16 (mGetCode R) xEmpty y₀ 10 ∧ y₀.regs 0 = 28 ∧ y₀.regs 1 = 0) ∧
      (∃ y₁, ExecWithin 16 (mGetCode R) xSingle y₁ 40 ∧
        y₁.regs 0 = 29 ∧ y₁.regs 1 = 28 ∧ y₁.mem (y₁.regs 1) = 200) := by
  intro S₀ O₀ OI₀ BRep R mem₀ xEmpty xSingle
  refine ⟨⟨?y0, ?r0, ?h00, ?h01⟩, ⟨?y1, ?r1, ?h10, ?h11, ?h1m⟩⟩
  case r0 =>
    apply ExecWithin.of_eval (fuel := 0) (n := ?t0)
    · rfl
    · decide
  case r1 =>
    apply ExecWithin.of_eval (fuel := 2) (n := ?t1)
    · rfl
    · decide
  all_goals decide +kernel

/-- Direct concrete evaluation via `ExecWithin.of_eval` for `mGetCode` on a 3-node balanced
arena (`5 ↦ 50`, `10 ↦ 100`, `20 ↦ 200`): left hit (`5 ↦ 50`), right hit (`20 ↦ 200`), and miss
(`15 ↦ none`). -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 16 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let R := natOrdRealization OI₀ BRep
    let mem₀ : ℕ → ℕ := fun a => match a with
      | 10 => 5 | 11 => 50 | 14 => 1 | 15 => 1
      | 16 => 20 | 17 => 200 | 20 => 1 | 21 => 1
      | 22 => 10 | 23 => 100 | 24 => 10 | 25 => 16 | 26 => 2 | 27 => 3
      | _ => 0
    let mkIn (k : ℕ) : Data 16 := ⟨![28, 0, 22, k, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (∃ yL, ExecWithin 16 (mGetCode R) (mkIn 5) yL 100 ∧
        yL.regs 0 = 29 ∧ yL.regs 1 = 28 ∧ yL.mem 28 = 50) ∧
      (∃ yR, ExecWithin 16 (mGetCode R) (mkIn 20) yR 100 ∧
        yR.regs 0 = 29 ∧ yR.regs 1 = 28 ∧ yR.mem 28 = 200) ∧
      (∃ yM, ExecWithin 16 (mGetCode R) (mkIn 15) yM 100 ∧
        yM.regs 0 = 28 ∧ yM.regs 1 = 0) := by
  intro S₀ O₀ OI₀ BRep R mem₀ mkIn
  refine ⟨⟨?yL, ?rL, ?hL0, ?hL1, ?hLm⟩, ⟨?yR, ?rR, ?hR0, ?hR1, ?hRm⟩,
    ⟨?yM, ?rM, ?hM0, ?hM1⟩⟩
  case rL =>
    apply ExecWithin.of_eval (fuel := 3) (n := ?tL)
    · rfl
    · decide
  case rR =>
    apply ExecWithin.of_eval (fuel := 3) (n := ?tR)
    · rfl
    · decide
  case rM =>
    apply ExecWithin.of_eval (fuel := 3) (n := ?tM)
    · rfl
    · decide
  all_goals decide +kernel

/-! ## 4. Opaque Base Sort (`Bool` under `.base ()` with Custom `OrdRealization`) -/

/-- Instantiate `mGet_execWithin` over an opaque base sort (`Bool` under `.base ()`) with a
custom `LawfulMapOrd` and `OrdRealization`, verifying both lookup hit (`true ↦ some 42`) and miss
(`false ↦ none`). -/
example :
    let S₀ : SortInterp Unit := { den := fun _ => Bool, words := fun _ _ => 1 }
    let O₀ : OpSig Unit :=
      { Op := Bool, dom := fun _ => .prod (.base ()) (.base ()), cod := fun _ => .bool,
        cost := fun _ => 1 }
    let OI₀ : OpsInterp S₀ O₀ :=
      { eval := fun isLt p => if isLt then (!p.1 && p.2) else (p.1 == p.2) }
    let BRep : BaseRepr S₀ 16 :=
      { Rep := fun _ _ _ b ptr => ptr = if b then 1 else 0
        fits := fun {_ _ _ b _} h => by cases b <;> subst h <;> decide
        frame := fun _ h => h
        unique := fun {_ _ _ b₁ b₂ _} h₁ h₂ => by cases b₁ <;> cases b₂ <;> simp_all }
    let eqE : Expr O₀ [.base (), .base ()] .bool := .op false (.pair .v0 .v1)
    let ltE : Expr O₀ [.base (), .base ()] .bool := .op true (.pair .v0 .v1)
    ∃ (R : OrdRealization OI₀ BRep eqE ltE 8) (gHit gMiss : Data 19),
      ExecWithin 16 (mGetCode R) ⟨![20, 0, 10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        fun a => match a with
          | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0⟩ gHit
        (mGetTimeBudget 2 R.eqTime R.ltTime) ∧
      ValRep BRep (gHit.regs (mGetHpReg 8)) gHit.mem (.opt .nat) (some 42)
        (gHit.regs (mGetResReg 8)) ∧
      ExecWithin 16 (mGetCode R) ⟨![20, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        fun a => match a with
          | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0⟩ gMiss
        (mGetTimeBudget 2 R.eqTime R.ltTime) ∧
      ValRep BRep (gMiss.regs (mGetHpReg 8)) gMiss.mem (.opt .nat) none
        (gMiss.regs (mGetResReg 8)) := by
  intro S₀ O₀ OI₀ BRep eqE ltE
  have hord : LawfulMapOrd OI₀ eqE ltE :=
    { eq_refl := fun a => by cases a <;> rfl
      eq_symm := fun a b => by cases a <;> cases b <;> rfl
      eq_trans := fun a b c => by
        cases a <;> cases b <;> cases c <;> simp [OI₀, eqE, Expr.eval, Expr.v0, Expr.v1, Env.get]
      lt_irrefl := fun a => by cases a <;> rfl
      lt_trans := fun a b c => by
        cases a <;> cases b <;> cases c <;> simp [OI₀, ltE, Expr.eval, Expr.v0, Expr.v1, Env.get]
      lt_congr_left := fun a b c => by
        cases a <;> cases b <;> cases c <;>
          simp [OI₀, eqE, ltE, Expr.eval, Expr.v0, Expr.v1, Env.get]
      lt_congr_right := fun a b c => by
        cases a <;> cases b <;> cases c <;>
          simp [OI₀, eqE, ltE, Expr.eval, Expr.v0, Expr.v1, Env.get]
      trichotomy := fun a b => by
        cases a <;> cases b <;> simp [OI₀, eqE, ltE, Expr.eval, Expr.v0, Expr.v1, Env.get] }
  let R : OrdRealization OI₀ BRep eqE ltE 8 :=
    { lhsReg := 0, rhsReg := 1, resReg := 2, hpReg := 3, oneReg := 4, inputs_nodup := by decide
      eqTime := 3, ltTime := 3, eqSpace := 0, ltSpace := 0
      eqCode := Code.branch (.eq 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
      ltCode := Code.branch (.lt 0 1) (.op (.copy 2 4)) (.op (.const 2 0))
      eq_isRandFree := ⟨trivial, trivial⟩, lt_isRandFree := ⟨trivial, trivial⟩
      eq_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
      lt_not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
      eq_exec := fun x a b _ _ hone _ _ _ ha hb _ => by
        cases a <;> cases b <;> simp only [BRep, ValRep, Fin.isValue] at ha hb
        · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
            Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
            by simp [hone, eqE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
        · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
            (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
            le_rfl, by simp [eqE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
        · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
            (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
            le_rfl, by simp [eqE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
        · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
            Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
            by simp [hone, eqE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
      lt_exec := fun x a b _ _ hone _ _ _ ha hb _ => by
        cases a <;> cases b <;> simp only [BRep, ValRep, Fin.isValue] at ha hb
        · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
            (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
            le_rfl, by simp [ltE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
        · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
            Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
            by simp [hone, ltE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
        · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
            (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
            le_rfl, by simp [ltE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
        · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
            (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
            le_rfl, by simp [ltE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩ }
  let mem₀ : ℕ → ℕ := fun a => match a with
    | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0
  let t₁ : MapAVL ((Ty.base ()).denote S₀) (Ty.nat.denote S₀) := .node (true, 42) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 20 mem₀ (ValRep BRep 20 mem₀ (.base ()))
      (ValRep BRep 20 mem₀ .nat) t₁ 10 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) rfl ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid OI₀ ltE := ⟨by
    simp [t₁, MapAVL.Ordered], by simp [t₁, AVLTree.HeightConsistent],
    by simp [t₁, AVLTree.Balanced]⟩
  have hSp : Fits 16 (20 + mGetSpaceBudget 2 R.eqSpace R.ltSpace) := by
    simp only [mGetSpaceBudget, R]; decide
  obtain ⟨gHit, hgHit, -, -, hOptHit⟩ := mGet_execWithin (cap := 2) (W := 1) (v := .nat) R hord
    true ht₁V (by decide)
    ⟨![20, 0, 10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by simp [Ty.Fits, S₀])
    (fun p hp => by simp [t₁] at hp; simp [Ty.Fits, S₀]) hSp rfl ht₁Rep
  obtain ⟨gMiss, hgMiss, -, -, hOptMiss⟩ := mGet_execWithin (cap := 2) (W := 1) (v := .nat) R hord
    false ht₁V (by decide)
    ⟨![20, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by simp [Ty.Fits, S₀])
    (fun p hp => by simp [t₁] at hp; simp [Ty.Fits, S₀]) hSp rfl ht₁Rep
  have hlHit : mapLookup (v := .nat) OI₀ eqE t₁.toList true = some 42 := by
    simp [t₁, eqE, OI₀, mapLookup, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hlMiss : mapLookup (v := .nat) OI₀ eqE t₁.toList false = none := by
    simp [t₁, eqE, OI₀, mapLookup, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨R, gHit, gMiss, hgHit, hlHit ▸ hOptHit, hgMiss, hlMiss ▸ hOptMiss⟩
