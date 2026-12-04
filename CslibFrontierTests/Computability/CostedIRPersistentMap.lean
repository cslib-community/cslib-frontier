/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Set

/-!
# Tests of `CostedIR.WordRAM.PersistentMap.{AVL, Balance, Get, Set}` through their public interface

This file is a `module` client with ordinary imports: every check is an `example` (zero public
declarations). The examples verify:

1. Computed `MapAVL.get` hit/miss results on a 6-node balanced tree and a boundary counterexample
   showing `MapAVL.get` disagrees with `mapLookup` when `MapAVL.Ordered` fails;
2. `ValRep (.map 3 .nat .nat)` via `MapAVL.Rep.to_valRep`, together with `mGet_execWithin` (hit
   and miss) and `PrefixFrame` on a balanced 3-node `MapAVL.Rep`;
3. Concrete `Code.eval` + `ExecWithin.of_eval` checks of `mGetCode` on empty, singleton, and
   multi-node arenas (both hit and miss);
4. Pure `MapAVL.rebuildBalance` rotations and `height_le_two_mul_bitLength`, plus `O(1)`
   Word-RAM allocation and single right rotation via `mkNodeCode_execWithin`,
   `balanceCode_execWithin`, and direct `Code.eval` / `ExecWithin.of_eval`;
5. End-to-end 3-step `mSet_execWithin` insertion, `PrefixFrame` persistence of the pre-update root
   at capacity `cap = 3`, capacity-overflow refusal for an absent key, and direct `Code.eval` /
   `ExecWithin.of_eval` runs of `mSetCode` (empty insert, singleton overwrite, and overflow no-op);
6. An opaque two-valued base sort (`Bool` under `.base ()`) with a custom `LawfulMapOrd` and
   `OrdRealization`, exercising `mGet_execWithin` and `mSet_execWithin`.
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

/-! ## 2. Proof-Level `MapAVL.Rep.to_valRep`, `ValRep (.map)`, and `mGet_execWithin` -/

/-- Verify `ValRep (.map 3 .nat .nat)` at address `22` via `MapAVL.Rep.to_valRep` and exercise the
public `mGet_execWithin` certificate (`10 ↦ some 100`) together with `PrefixFrame`. -/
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
      | 22 => 10 | 23 => 100 | 26 => 1 | 27 => 1 | _ => 0
    ValRep BRep 28 mem₀ (.map 3 .nat .nat) [(10, 100)] 22 ∧
      ∃ y : Data 16,
        ExecWithin 16 (mGetCode R.toOrdCode)
          ⟨![28, 0, 22, 10, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
          y (mGetTimeBudget 3 R.eqTime R.ltTime) ∧
        PrefixFrame 28 28 (y.regs 0) mem₀ y.mem ∧
        ValRep BRep (y.regs (mGetHpReg 5)) y.mem (.opt .nat) (some 100)
          (y.regs (mGetResReg 5)) := by
  intro S₀ O₀ OI₀ BRep R mem₀
  let eqE := (MapKeyOrd.nat O₀).eqE
  let ltE := (MapKeyOrd.nat O₀).ltE
  let hord : LawfulMapOrd OI₀ eqE ltE := LawfulMapOrd.nat OI₀
  let t₁ : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) := .node (10, 100) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 28 mem₀ (ValRep BRep 28 mem₀ .nat) (ValRep BRep 28 mem₀ .nat)
      t₁ 22 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid OI₀ ltE := ⟨by simp [t₁, MapAVL.Ordered],
    by simp [t₁, AVLTree.HeightConsistent], by simp [t₁, AVLTree.Balanced]⟩
  have hval : ValRep BRep 28 mem₀ (.map 3 .nat .nat) [(10, 100)] 22 :=
    ht₁Rep.to_valRep hord ht₁V.1 (by decide)
  have ht₁Keys : ∀ p ∈ t₁.toList, (Ty.nat).Fits S₀ 8 p.1 := fun p hp => by
    simp only [t₁, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; change RAM.bitLength _ ≤ 8; decide
  have hlog : RAM.bitLength 3 = 2 := by decide
  have hSp : Fits 16 (28 + mGetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    simp only [mGetSpaceBudget, R, natOrdRealization, hlog]; decide
  obtain ⟨y, hy, hext, -, hOpt⟩ := mGet_execWithin (cap := 3) (W := 8) (v := .nat)
    R hord 10 ht₁V (by decide) ⟨![28, 0, 22, 10, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by change RAM.bitLength 10 ≤ 8; decide) ht₁Keys hSp
    ⟨rfl, by decide⟩ ht₁Rep
  have hl : mapLookup (v := .nat) OI₀ eqE t₁.toList 10 = some 100 := by
    simp [t₁, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨hval, y, hy, hext, hl ▸ hOpt⟩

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
    (∃ y₀, ExecWithin 16 (mGetCode R.toOrdCode) xEmpty y₀ 10 ∧ y₀.regs 0 = 28 ∧ y₀.regs 1 = 0) ∧
      (∃ y₁, ExecWithin 16 (mGetCode R.toOrdCode) xSingle y₁ 40 ∧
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
    (∃ yL, ExecWithin 16 (mGetCode R.toOrdCode) (mkIn 5) yL 100 ∧
        yL.regs 0 = 29 ∧ yL.regs 1 = 28 ∧ yL.mem 28 = 50) ∧
      (∃ yR, ExecWithin 16 (mGetCode R.toOrdCode) (mkIn 20) yR 100 ∧
        yR.regs 0 = 29 ∧ yR.regs 1 = 28 ∧ yR.mem 28 = 200) ∧
      (∃ yM, ExecWithin 16 (mGetCode R.toOrdCode) (mkIn 15) yM 100 ∧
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
      ExecWithin 16 (mGetCode R.toOrdCode)
        ⟨![20, 0, 10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          fun a => match a with
            | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0⟩ gHit
        (mGetTimeBudget 2 R.eqTime R.ltTime) ∧
      ValRep BRep (gHit.regs (mGetHpReg 8)) gHit.mem (.opt .nat) (some 42)
        (gHit.regs (mGetResReg 8)) ∧
      ExecWithin 16 (mGetCode R.toOrdCode)
        ⟨![20, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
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

/-! ## 5. Pure `MapAVL` Rotations and `balanceCode` Arena Rebalancing -/

/-- Right rotation and left-right double rotation via `MapAVL.rebuildBalance`, plus the
logarithmic height bound `height_le_two_mul_bitLength`. -/
example :
    let leaf (k v : ℕ) : MapAVL ℕ ℕ := .node (k, v) 1 .nil .nil
    let t10 : MapAVL ℕ ℕ := .node (10, 100) 2 (leaf 5 50) (leaf 20 200)
    let tBal : MapAVL ℕ ℕ := MapAVL.rebuildBalance [(10, 100, false, .nil), (20, 200, false, .nil)]
      (leaf 5 50)
    let dbl : MapAVL ℕ ℕ :=
      MapAVL.rebuildBalance
        [(15, 150, false, .nil), (10, 100, true, leaf 5 50), (20, 200, false, leaf 30 300)]
        (leaf 12 120)
    tBal = t10 ∧
      dbl = .node (15, 150) 3 (.node (10, 100) 2 (leaf 5 50) (leaf 12 120))
        (.node (20, 200) 2 .nil (leaf 30 300)) ∧
      dbl.cachedHeight ≤ 2 * RAM.bitLength 6 := by
  intro leaf t10 tBal dbl
  have h1 : tBal = t10 := by rfl
  have h2 : dbl = .node (15, 150) 3 (.node (10, 100) 2 (leaf 5 50) (leaf 12 120))
      (.node (20, 200) 2 .nil (leaf 30 300)) := by
    rfl
  have hhc : dbl.HeightConsistent := by rw [h2]; simp [leaf, AVLTree.HeightConsistent]
  have hbal : dbl.Balanced := by rw [h2]; simp [leaf, AVLTree.Balanced]
  have hsz : dbl.numNodes ≤ 6 := by rw [h2]; simp [leaf]
  exact ⟨h1, h2, MapAVL.height_le_two_mul_bitLength hhc hbal hsz⟩

/-- Allocating `[20 ↦ 200]`, `[10 ↦ 100]` with left child `[20 ↦ 200]`, and rebalancing root
`30 ↦ 300` on that left subtree via `balanceCode` performs a single right rotation with root
`10 ↦ 100` in at most `168` instructions and `18` arena words. -/
example :
    let x₀ : Data 24 :=
      ⟨![1, 0, 0, 1, 20, 200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], fun _ => 0⟩
    ∃ y₁ y₂ y₃,
      ExecWithin 16 (mkNodeCode 0 7 8 2 3 4 5 6 9 11 22 23) x₀ y₁ 40 ∧
      ExecWithin 16 (mkNodeCode 0 6 8 2 3 4 5 7 9 11 22 23)
        ((y₁.set 4 10).set 5 100) y₂ 40 ∧
      ExecWithin 16 balanceCode
        ((((y₂.set 4 30).set 5 300).set 6 (y₂.regs 6)).set 7 0) y₃ 168 ∧
      y₃.mem (y₃.regs 1) = 10 ∧
      y₃.mem (y₃.regs 1 + 4) = 2 ∧
      y₃.mem (y₃.regs 1 + 5) = 3 := by
  intro x₀
  let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
  let BRep : BaseRepr S₀ 16 :=
    { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
      unique := fun {b} => b.elim }
  have h20 : ValRep BRep (x₀.regs 0) x₀.mem .nat 20 (x₀.regs 4) := ⟨rfl, by decide⟩
  have h200 : ValRep BRep (x₀.regs 0) x₀.mem .nat 200 (x₀.regs 5) := ⟨rfl, by decide⟩
  obtain ⟨y₁, hy₁, hy₁0, -, hrep₁, hy₁r⟩ := mkNodeCode_execWithin (BRep := BRep)
    (k := .nat) (v := .nat) (l := (.nil : MapAVL ℕ ℕ)) (rT := (.nil : MapAVL ℕ ℕ))
    0 7 8 2 3 4 5 6 9 11 22 23 x₀
    (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) h20 h200 .nil .nil
  set x₂ := (y₁.set 4 10).set 5 100
  have hx₂0 : x₂.regs 0 = 7 := by simp [x₂, hy₁0, x₀]
  have hx₂2 : x₂.regs 2 = 0 := by simp [x₂, hy₁r 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₀]
  have hx₂3 : x₂.regs 3 = 1 := by simp [x₂, hy₁r 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₀]
  have hx₂6 : x₂.regs 6 = 0 := by simp [x₂, hy₁r 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₀]
  have hx₂9 : x₂.regs 9 = 0 := by simp [x₂, hy₁r 9 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), x₀]
  obtain ⟨y₂, hy₂, hy₂0, -, hrep₂, hy₂r⟩ := mkNodeCode_execWithin (BRep := BRep)
    (k := .nat) (v := .nat) (k₀ := 10) (v₀ := 100)
    (l := AVLTree.mkNode (20, 200) .nil .nil) (rT := .nil)
    0 6 8 2 3 4 5 7 9 11 22 23 x₂ (by decide) (by omega) hx₂2 hx₂3 (by rw [hx₂0]; decide)
    (by decide) (by decide) ⟨by simp [x₂], by decide⟩ ⟨by simp [x₂], by decide⟩
    (by simpa [x₂, hy₁0] using hrep₁) (by rw [hx₂9]; exact .nil)
  set x₃ := (((y₂.set 4 30).set 5 300).set 6 (y₂.regs 6)).set 7 0
  have hx₃0 : x₃.regs 0 = 13 := by simp [x₃, hy₂0, hx₂0]
  have hx₃2 : x₃.regs 2 = 0 := by simp [x₃, hy₂r 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hx₂2]
  have hx₃3 : x₃.regs 3 = 1 := by simp [x₃, hy₂r 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), hx₂3]
  obtain ⟨y₃, hy₃, -, -, hrep₃⟩ := balanceCode_execWithin (BRep := BRep)
    (k := .nat) (v := .nat) (k₀ := 30) (v₀ := 300)
    (l := AVLTree.mkNode (10, 100) (AVLTree.mkNode (20, 200) .nil .nil) .nil) (rT := .nil)
    x₃ (by omega) hx₃2 hx₃3 (by rw [hx₃0]; decide) (by decide)
    (by simp [AVLTree.HeightConsistent, AVLTree.mkNode]) trivial
    ⟨by simp [x₃], by decide⟩ ⟨by simp [x₃], by decide⟩
    (by simpa [x₃, hy₂0] using hrep₂) (by have : x₃.regs 7 = 0 := rfl; rw [this]; exact .nil)
  have hrt : AVLTree.balance (30, 300)
      (AVLTree.mkNode (10, 100) (AVLTree.mkNode (20, 200) .nil .nil) .nil) .nil =
      .node (10, 100) 2 (.node (20, 200) 1 .nil .nil) (.node (30, 300) 1 .nil .nil) := rfl
  rw [hrt] at hrep₃
  cases hrep₃ with
  | node _ _ _ _ _ _ hcell hk _ _ _ =>
    have h0 := hcell 0
    simp only [Block.read, Fin.val_zero, Nat.add_zero] at h0
    have h4 : y₃.mem (y₃.regs 1 + 4) = 2 := by simpa [Block.Realizes, Block.read] using hcell 4
    have h5 : y₃.mem (y₃.regs 1 + 5) = 3 := by simpa [Block.Realizes, Block.read] using hcell 5
    exact ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, by rw [h0, hk.1]; rfl, h4, h5⟩

/-- Direct concrete evaluation via `ExecWithin.of_eval` for `balanceCode` on a balanced fork
around `(20, 200)` with leaves `[10 ↦ 100]` and `[30 ↦ 300]`. -/
example :
    let mem₀ : ℕ → ℕ := fun a => match a with
      | 10 => 10 | 11 => 100 | 14 => 1 | 15 => 1
      | 16 => 30 | 17 => 300 | 20 => 1 | 21 => 1
      | _ => 0
    let x₀ : Data 24 := ⟨fun i => match i.val with
      | 0 => 22 | 3 => 1 | 4 => 20 | 5 => 200 | 6 => 10 | 7 => 16 | _ => 0, mem₀⟩
    ∃ y, ExecWithin 16 balanceCode x₀ y 168 ∧
      y.regs 0 = 28 ∧ y.regs 1 = 22 ∧
      y.mem 22 = 20 ∧ y.mem 23 = 200 ∧ y.mem 24 = 10 ∧ y.mem 25 = 16 ∧
      y.mem 26 = 2 ∧ y.mem 27 = 3 := by
  intro mem₀ x₀
  have hOk : (match Code.eval 16 0 balanceCode x₀ with
      | none => false
      | some (y, t) => decide (t ≤ 168) && y.regs 0 == 28 && y.regs 1 == 22 &&
          y.mem 22 == 20 && y.mem 23 == 200 && y.mem 24 == 10 && y.mem 25 == 16 &&
          y.mem 26 == 2 && y.mem 27 == 3) = true := by
    decide +kernel
  cases hev : Code.eval 16 0 balanceCode x₀ with
  | none => simp [hev] at hOk
  | some p =>
    rcases p with ⟨y, t⟩
    rw [hev] at hOk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨ht, h0⟩, h1⟩, hk⟩, hv⟩, hl⟩, hr⟩, hh⟩, hs⟩
    exact ⟨y, ExecWithin.of_eval hev ht, h0, h1, hk, hv, hl, hr, hh, hs⟩

/-! ## 6. Multi-Step `mSet` + `mGet` Persistence & Capacity Overflow -/

/-- Insert `(20, 200)`, `(10, 100)`, and `(5, 50)` sequentially via `mSet_execWithin` at `w = 16`,
`cap = 3`, checking `Valid`, `MapEquiv`, and `ValRep (.map 3 .nat .nat)`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 16 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let eqE := (MapKeyOrd.nat O₀).eqE
    ∃ (y₃ : Data 47) (t₃ : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀)),
      t₃.Valid OI₀ (MapKeyOrd.nat O₀).ltE ∧ t₃.numNodes = 3 ∧
      mapLookup (v := .nat) OI₀ eqE t₃.toList 5 = some 50 ∧
      mapLookup (v := .nat) OI₀ eqE t₃.toList 10 = some 100 ∧
      mapLookup (v := .nat) OI₀ eqE t₃.toList 20 = some 200 ∧
      ValRep BRep (y₃.regs (mSetHpReg 5)) y₃.mem (.map 3 .nat .nat) t₃.toList
        (y₃.regs (mSetResReg 5)) := by
  intro S₀ O₀ OI₀ BRep eqE
  let R := natOrdRealization OI₀ BRep
  have hord : LawfulMapOrd OI₀ eqE (MapKeyOrd.nat O₀).ltE := LawfulMapOrd.nat OI₀
  have hlog : RAM.bitLength 3 = 2 := by decide
  let x₀ : Data 47 := ⟨fun i => match i.val with
    | 0 => 1 | 3 => 20 | 4 => 200 | 6 => 1 | _ => 0, fun _ => 0⟩
  have hm0 : mSetHpReg 5 = 0 := by decide
  have hSp₀ : Fits 16 (x₀.regs (mSetHpReg 5) + mSetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    rw [hm0]; simp only [x₀, mSetSpaceBudget, R, natOrdRealization, hlog]; decide
  obtain ⟨y₁, t₁, hy₁, hext₁, hsp₁, ht₁V, ht₁Cap, ht₁Keys, ht₁Eq, ht₁Rep, -⟩ :=
    mSet_execWithin (cap := 3) (W := 8) (v := .nat) (t := (.nil : MapAVL _ _)) R hord 20 200
      ⟨trivial, trivial, trivial⟩ (by decide) x₀ (by decide) rfl rfl (by decide)
      (by decide) (by change RAM.bitLength 20 ≤ 8; decide) (fun _ h => by simp at h)
      hSp₀ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil
  have hy₁z : y₁.regs 5 = 0 := hy₁.regs_eq (mSet_preserves 3 R.toOrdCode).2.2.2.1
  have hy₁o : y₁.regs 6 = 1 := hy₁.regs_eq (mSet_preserves 3 R.toOrdCode).2.2.2.2
  have hy₁b : y₁.regs 0 ≤ 91 := by
    simpa [x₀, mSetHpReg, mSetSpaceBudget, R, natOrdRealization, hlog] using hsp₁
  set x₂ := ((y₁.set 2 (y₁.regs 1)).set 3 10).set 4 100
  have hSp₂ : Fits 16 (x₂.regs (mSetHpReg 5) + mSetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    have hx₂0 : x₂.regs 0 = y₁.regs 0 := rfl
    change x₂.regs 0 + _ < 2 ^ 16; rw [hx₂0]
    simp only [mSetSpaceBudget, R, natOrdRealization, hlog]
    exact lt_of_le_of_lt (Nat.add_le_add_right hy₁b _) (by decide)
  obtain ⟨y₂, t₂, hy₂, hext₂, hsp₂, ht₂V, ht₂Cap, ht₂Keys, ht₂Eq, ht₂Rep, -⟩ :=
    mSet_execWithin (cap := 3) (W := 8) (v := .nat) R hord 10 100 ht₁V ht₁Cap x₂
      (hext₁.le.trans' (by decide)) hy₁z hy₁o (by decide) (by decide)
      (by change RAM.bitLength 10 ≤ 8; decide) ht₁Keys hSp₂ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ht₁Rep
  have hy₂z : y₂.regs 5 = 0 := (hy₂.regs_eq (mSet_preserves 3 R.toOrdCode).2.2.2.1).trans hy₁z
  have hy₂o : y₂.regs 6 = 1 := (hy₂.regs_eq (mSet_preserves 3 R.toOrdCode).2.2.2.2).trans hy₁o
  have hy₂b : y₂.regs 0 ≤ 181 := by
    have hx₂0 : x₂.regs 0 = y₁.regs 0 := rfl
    rw [hm0] at hsp₂; simp only [mSetSpaceBudget, R, natOrdRealization, hlog, hx₂0] at hsp₂; omega
  set x₃ := ((y₂.set 2 (y₂.regs 1)).set 3 5).set 4 50
  have hSp₃ : Fits 16 (x₃.regs (mSetHpReg 5) + mSetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    have hx₃0 : x₃.regs 0 = y₂.regs 0 := rfl
    change x₃.regs 0 + _ < 2 ^ 16; rw [hx₃0]
    simp only [mSetSpaceBudget, R, natOrdRealization, hlog]
    exact lt_of_le_of_lt (Nat.add_le_add_right hy₂b _) (by decide)
  obtain ⟨y₃, t₃, hy₃, -, -, ht₃V, ht₃Cap, -, ht₃Eq, -, ht₃Val⟩ :=
    mSet_execWithin (cap := 3) (W := 8) (v := .nat) R hord 5 50 ht₂V ht₂Cap x₃
      (hext₂.le.trans' (hext₁.le.trans' (by decide))) hy₂z hy₂o (by decide) (by decide)
      (by change RAM.bitLength 5 ≤ 8; decide) ht₂Keys hSp₃ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ht₂Rep
  have hm₁ : MapWellFormed (v := .nat) OI₀ 3 eqE (mSetVal (v := .nat) OI₀ 3 eqE [] 20 200) :=
    MapWellFormed.mSetVal hord.toLawfulMapEq ⟨by decide, .nil⟩ 20 200
  have hm₂ : MapWellFormed (v := .nat) OI₀ 3 eqE
      (mSetVal (v := .nat) OI₀ 3 eqE (mSetVal (v := .nat) OI₀ 3 eqE [] 20 200) 10 100) :=
    MapWellFormed.mSetVal hord.toLawfulMapEq hm₁ 10 100
  have heq₂ : MapEquiv (v := .nat) OI₀ eqE t₂.toList
      (mSetVal (v := .nat) OI₀ 3 eqE (mSetVal (v := .nat) OI₀ 3 eqE [] 20 200) 10 100) :=
    fun z => (ht₂Eq z).trans (MapEquiv.mSetVal (v := .nat) hord.toLawfulMapEq
      (ht₁V.1.mapWellFormed hord ht₁Cap) hm₁ ht₁Eq 10 100 z)
  have heq₃ : MapEquiv (v := .nat) OI₀ eqE t₃.toList
      (mSetVal (v := .nat) OI₀ 3 eqE
        (mSetVal (v := .nat) OI₀ 3 eqE (mSetVal (v := .nat) OI₀ 3 eqE [] 20 200) 10 100) 5 50) :=
    fun z => (ht₃Eq z).trans (MapEquiv.mSetVal (v := .nat) hord.toLawfulMapEq
      (ht₂V.1.mapWellFormed hord ht₂Cap) hm₂ heq₂ 5 50 z)
  have hlen3 : t₃.numNodes = 3 := by
    rw [t₃.numNodes_eq_length_toList, MapEquiv.length_eq hord.toLawfulMapEq
      (ht₃V.1.mapWellFormed hord ht₃Cap).2
      (MapWellFormed.mSetVal hord.toLawfulMapEq hm₂ 5 50).2 heq₃]
    decide
  refine ⟨y₃, t₃, ht₃V, hlen3, ?_, ?_, ?_, ht₃Val⟩
  · rw [heq₃ 5]; simp [mSetVal, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  · rw [heq₃ 10]
    simp [mSetVal, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  · rw [heq₃ 20]
    simp [mSetVal, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]

/-- Persistence across `mSetCode` and capacity-overflow refusal at `cap = 3`: updating `10 ↦ 999`
at capacity yields `some 999` at the new root while `mGet_execWithin` on the old root in post-update
memory still yields `some 100`, and inserting absent key `99` into the full map leaves it
semantically unchanged. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 16 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let R := natOrdRealization OI₀ BRep
    let eqE := (MapKeyOrd.nat O₀).eqE
    let t₃ : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀) :=
      .node (10, 100) 2 (.node (5, 50) 1 .nil .nil) (.node (20, 200) 1 .nil .nil)
    ∀ (x₀ : Data 47),
      1 ≤ x₀.regs 0 → x₀.regs 5 = 0 → x₀.regs 6 = 1 →
      x₀.regs 3 = 10 → x₀.regs 4 = 999 → Fits 16 (x₀.regs 0 + 300) →
      MapAVL.Rep 16 (x₀.regs 0) x₀.mem (ValRep BRep (x₀.regs 0) x₀.mem .nat)
        (ValRep BRep (x₀.regs 0) x₀.mem .nat) t₃ (x₀.regs 2) →
      ∃ (y₄ : Data 47) (t₄ t₅ : MapAVL (Ty.nat.denote S₀) (Ty.nat.denote S₀)) (gOld gNew : Data 16),
        MapEquiv (v := .nat) OI₀ eqE t₄.toList (mSetVal (v := .nat) OI₀ 3 eqE t₃.toList 10 999) ∧
        ExecWithin 16 (mGetCode R.toOrdCode) ⟨fun i => match i.val with
          | 0 => y₄.regs 0 | 2 => x₀.regs 2 | 3 => 10 | 5 => 1 | _ => 0, y₄.mem⟩ gOld
          (mGetTimeBudget 3 R.eqTime R.ltTime) ∧
        ValRep BRep (gOld.regs (mGetHpReg 5)) gOld.mem (.opt .nat) (some 100)
          (gOld.regs (mGetResReg 5)) ∧
        ExecWithin 16 (mGetCode R.toOrdCode) ⟨fun i => match i.val with
          | 0 => y₄.regs 0 | 2 => y₄.regs 1 | 3 => 10 | 5 => 1 | _ => 0, y₄.mem⟩ gNew
          (mGetTimeBudget 3 R.eqTime R.ltTime) ∧
        ValRep BRep (gNew.regs (mGetHpReg 5)) gNew.mem (.opt .nat) (some 999)
          (gNew.regs (mGetResReg 5)) ∧
        MapEquiv (v := .nat) OI₀ eqE t₅.toList t₃.toList ∧
        mapLookup (v := .nat) OI₀ eqE t₅.toList 99 = none := by
  intro S₀ O₀ OI₀ BRep R eqE t₃ x₀ hpos hzero hone hk10 hv999 hFit ht₃Rep
  let ltE := (MapKeyOrd.nat O₀).ltE
  have hord : LawfulMapOrd OI₀ eqE ltE := LawfulMapOrd.nat OI₀
  have hlog : RAM.bitLength 3 = 2 := by decide
  have ht₃V : t₃.Valid OI₀ ltE := ⟨by
    simp [t₃, MapAVL.Ordered, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get],
    by simp [t₃, AVLTree.HeightConsistent], by simp [t₃, AVLTree.Balanced]⟩
  have ht₃Keys : ∀ p ∈ t₃.toList, (Ty.nat).Fits S₀ 8 p.1 := fun p hp => by
    simp only [t₃, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> change RAM.bitLength _ ≤ 8 <;> decide
  have hm0 : mSetHpReg 5 = 0 := by decide
  have hSp₄ : Fits 16 (x₀.regs (mSetHpReg 5) + mSetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    rw [hm0]; simp only [mSetSpaceBudget, R, natOrdRealization, hlog]; exact hFit.of_le (by omega)
  obtain ⟨y₄, t₄, _, hext₄, hsp₄, ht₄V, ht₄Cap, ht₄Keys, ht₄Eq, ht₄Rep, -⟩ :=
    mSet_execWithin (cap := 3) (W := 8) (v := .nat) R hord 10 999 ht₃V (by decide) x₀
      hpos hzero hone (by decide) (by decide) (by change RAM.bitLength 10 ≤ 8; decide)
      ht₃Keys hSp₄ ⟨hk10, by decide⟩ ⟨hv999, by decide⟩ ht₃Rep
  have hSpGet : Fits 16 (y₄.regs 0 + mGetSpaceBudget 3 R.eqSpace R.ltSpace) := by
    rw [hm0] at hsp₄
    simp only [mSetSpaceBudget, R, natOrdRealization, hlog] at hsp₄
    simp only [mGetSpaceBudget, R, natOrdRealization, hlog]
    exact hFit.of_le (by omega)
  obtain ⟨gOld, hgOld, -, -, hOldOpt⟩ := mGet_execWithin (cap := 3) (W := 8) (v := .nat) R hord 10
    ht₃V (by decide) ⟨fun i => match i.val with
      | 0 => y₄.regs 0 | 2 => x₀.regs 2 | 3 => 10 | 5 => 1 | _ => 0, y₄.mem⟩
    (hext₄.le.trans' hpos) rfl rfl (by decide) (by change RAM.bitLength 10 ≤ 8; decide) ht₃Keys
    hSpGet ⟨rfl, by decide⟩
    (MapAVL.Rep.frame hext₄ (fun _ _ => ValRep.frame hext₄) (fun _ _ => ValRep.frame hext₄) ht₃Rep)
  obtain ⟨gNew, hgNew, -, -, hNewOpt⟩ := mGet_execWithin (cap := 3) (W := 8) (v := .nat) R hord 10
    ht₄V ht₄Cap ⟨fun i => match i.val with
      | 0 => y₄.regs 0 | 2 => y₄.regs 1 | 3 => 10 | 5 => 1 | _ => 0, y₄.mem⟩
    (hext₄.le.trans' hpos) rfl rfl (by decide) (by change RAM.bitLength 10 ≤ 8; decide) ht₄Keys
    hSpGet ⟨rfl, by decide⟩ ht₄Rep
  let xMiss : Data 47 := ⟨fun i => match i.val with
    | 0 => x₀.regs 0 | 2 => x₀.regs 2 | 3 => 99 | 4 => 999 | 6 => 1 | _ => 0, x₀.mem⟩
  obtain ⟨_, t₅, -, -, -, -, -, -, ht₅Eq, -, -⟩ :=
    mSet_execWithin (cap := 3) (W := 8) (v := .nat) R hord 99 999 ht₃V (by decide) xMiss
      hpos rfl rfl (by decide) (by decide) (by change RAM.bitLength 99 ≤ 8; decide)
      ht₃Keys hSp₄ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ht₃Rep
  have hlOld : mapLookup (v := .nat) OI₀ eqE t₃.toList 10 = some 100 := by
    simp [t₃, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hlNew : mapLookup (v := .nat) OI₀ eqE t₄.toList 10 = some 999 := by
    rw [ht₄Eq 10]
    simp [t₃, mSetVal, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have heq₅ : MapEquiv (v := .nat) OI₀ eqE t₅.toList t₃.toList := fun z => by
    rw [ht₅Eq z]
    simp [t₃, eqE, mSetVal, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨y₄, t₄, t₅, gOld, gNew, ht₄Eq, hgOld, hlOld ▸ hOldOpt, hgNew, hlNew ▸ hNewOpt, heq₅,
    by rw [heq₅ 99]; simp [t₃, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩

/-- Instantiate `mSet_execWithin` and `mGet_execWithin` together over the opaque `Bool` sort
(`true ↦ 42`), inserting into `MapAVL.nil` and reading back `some 42`. -/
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
    ∃ (R : OrdRealization OI₀ BRep eqE ltE 8) (y : Data 50) (g : Data 19),
      ExecWithin 16 (mGetCode R.toOrdCode) ⟨fun i => match i.val with
        | 0 => y.regs 0 | 2 => y.regs 1 | 3 => 1 | 5 => 1 | _ => 0, y.mem⟩ g
        (mGetTimeBudget 2 R.eqTime R.ltTime) ∧
      ValRep BRep (g.regs (mGetHpReg 8)) g.mem (.opt .nat) (some 42)
        (g.regs (mGetResReg 8)) := by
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
  have hlog : RAM.bitLength 2 = 2 := by decide
  let x₀ : Data 50 := ⟨fun i => match i.val with
    | 0 => 1 | 3 => 1 | 4 => 42 | 6 => 1 | _ => 0, fun _ => 0⟩
  have hm0 : mSetHpReg 8 = 0 := by decide
  have hSp₀ : Fits 16 (x₀.regs (mSetHpReg 8) + mSetSpaceBudget 2 R.eqSpace R.ltSpace) := by
    rw [hm0]; simp only [x₀, mSetSpaceBudget, R, hlog]; decide
  obtain ⟨y, t₁, -, hext, hsp, ht₁V, ht₁Cap, ht₁Keys, ht₁Eq, ht₁Rep, -⟩ :=
    mSet_execWithin (cap := 2) (W := 1) (v := .nat) (t := (.nil : MapAVL _ _)) R hord true 42
      ⟨trivial, trivial, trivial⟩ (by decide) x₀ (by decide) rfl rfl (by decide) (by decide)
      (by simp [Ty.Fits, S₀]) (fun _ h => by simp at h) hSp₀ rfl ⟨rfl, by decide⟩ .nil
  have hy0b : y.regs 0 ≤ 91 := by
    simpa [x₀, mSetHpReg, mSetSpaceBudget, R, hlog] using hsp
  have hSpG : Fits 16 (y.regs 0 + mGetSpaceBudget 2 R.eqSpace R.ltSpace) := by
    change y.regs 0 + _ < 2 ^ 16; simp only [mGetSpaceBudget, R, hlog]; omega
  obtain ⟨g, hg, -, -, hOpt⟩ := mGet_execWithin (cap := 2) (W := 1) (v := .nat) R hord true
    ht₁V ht₁Cap ⟨fun i => match i.val with
      | 0 => y.regs 0 | 2 => y.regs 1 | 3 => 1 | 5 => 1 | _ => 0, y.mem⟩
    (hext.le.trans' (by decide)) rfl rfl (by decide) (by simp [Ty.Fits, S₀])
    ht₁Keys hSpG rfl ht₁Rep
  have hl42 : mapLookup (v := .nat) OI₀ eqE t₁.toList true = some 42 := by
    rw [ht₁Eq true]; simp [mSetVal, mapLookup, eqE, OI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨R, y, g, hg, hl42 ▸ hOpt⟩

/-- Direct concrete evaluation via `ExecWithin.of_eval` for `mSetCode`: insert into an empty map
(`42 ↦ 420`), overwrite an existing root (`10 ↦ 999`), and capacity-overflow no-op at `cap = 1`
returning the existing root unchanged. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 16 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let R := natOrdRealization OI₀ BRep
    let memFull : ℕ → ℕ := fun a => match a with
      | 10 => 10 | 11 => 100 | 14 => 1 | 15 => 1 | _ => 0
    let mkIn (mem : ℕ → ℕ) (hp root key val : ℕ) : Data 47 :=
      ⟨fun i => match i.val with
        | 0 => hp | 2 => root | 3 => key | 4 => val | 6 => 1 | _ => 0, mem⟩
    (∃ yE, ExecWithin 16 (mSetCode 2 R.toOrdCode) (mkIn (fun _ => 0) 10 0 42 420) yE
        (mSetTimeBudget 2 R.eqTime R.ltTime) ∧
        yE.regs 0 = 16 ∧ yE.regs 1 = 10 ∧
        yE.mem 10 = 42 ∧ yE.mem 11 = 420 ∧ yE.mem 14 = 1 ∧ yE.mem 15 = 1) ∧
      (∃ yW, ExecWithin 16 (mSetCode 1 R.toOrdCode) (mkIn memFull 16 10 10 999) yW
        (mSetTimeBudget 1 R.eqTime R.ltTime) ∧
        yW.regs 0 = 22 ∧ yW.regs 1 = 16 ∧
        yW.mem 16 = 10 ∧ yW.mem 17 = 999 ∧ yW.mem 20 = 1 ∧ yW.mem 21 = 1) ∧
      (∃ yO, ExecWithin 16 (mSetCode 1 R.toOrdCode) (mkIn memFull 16 10 20 200) yO
        (mSetTimeBudget 1 R.eqTime R.ltTime) ∧
        yO.regs 0 = 19 ∧ yO.regs 1 = 10) := by
  intro S₀ O₀ OI₀ BRep R memFull mkIn
  refine ⟨⟨?yE, ?rE, ?hE0, ?hE1, ?hEk, ?hEv, ?hEh, ?hEs⟩, ?gW, ⟨?yO, ?rO, ?hO0, ?hO1⟩⟩
  case rE =>
    apply ExecWithin.of_eval (fuel := 0) (n := ?tE)
    · rfl
    · decide
  case gW =>
    have hOk : (match Code.eval 16 2 (mSetCode 1 R.toOrdCode) (mkIn memFull 16 10 10 999) with
        | none => false
        | some (yW, tW) => decide (tW ≤ mSetTimeBudget 1 R.eqTime R.ltTime) &&
            yW.regs 0 == 22 && yW.regs 1 == 16 &&
            yW.mem 16 == 10 && yW.mem 17 == 999 && yW.mem 20 == 1 && yW.mem 21 == 1) = true := by
      decide +kernel
    cases hev : Code.eval 16 2 (mSetCode 1 R.toOrdCode) (mkIn memFull 16 10 10 999) with
    | none => simp [hev] at hOk
    | some p =>
      rcases p with ⟨yW, tW⟩
      rw [hev] at hOk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨⟨ht, h0⟩, h1⟩, hk⟩, hv⟩, hh⟩, hs⟩
      exact ⟨yW, ExecWithin.of_eval hev ht, h0, h1, hk, hv, hh, hs⟩
  case rO =>
    apply ExecWithin.of_eval (fuel := 1) (n := ?tO)
    · rfl
    · decide
  all_goals decide +kernel
