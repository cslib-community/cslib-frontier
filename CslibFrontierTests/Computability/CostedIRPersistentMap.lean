/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Balance
meta import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Get
meta import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Balance

/-!
# Tests of `CostedIR.WordRAM.PersistentMap.{AVL, Balance, Get}` through their public interface

This file is a `module` client verifying `MapAVL`, `mGetCode`, `MapAVL.rebuildBalance`, and
`balanceCode` via both concrete `#guard` `Code.eval` tests and proof-level `example` witnesses:

1. Computed `MapAVL.get` hit/miss results on a 6-node balanced tree and a boundary counterexample
   showing `MapAVL.get` disagrees with `mapLookup` when `MapAVL.Ordered` fails;
2. `ValRep (.map 3 .nat .nat)` via `MapAVL.Rep.to_valRep`, together with `mGet_execWithin` (hit)
   and `PrefixFrame` on a `MapAVL.Rep` singleton;
3. Concrete `#guard` (`Code.eval`) checks of `mGetCode` on empty, singleton, and 3-node arenas
   (both hit and miss);
4. An opaque two-valued base sort (`Bool` under `.base ()`) with a shared `boolOrdRealization`,
   exercising `mGet_execWithin` on hit and miss;
5. Pure `MapAVL.rebuildBalance` rotations with `MapAVL.ZipperFrame`, the logarithmic height bound
   `height_le_two_mul_bitLength`, and a `MapAVL.rebuildBalance_spec` non-vacuity witness;
6. A `balanceCode_execWithin` single-right-rotation non-vacuity witness on a directly constructed
   2-node arena, plus concrete `#guard` (`Code.eval`) checks of `balanceCode` across a balanced
   fork and all four rotation shapes (`LL`, `RR`, `LR`, `RL`).
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM

set_option linter.privateModule false
set_option linter.hashCommand false

private abbrev emptyS₀ : SortInterp Empty :=
  { den := Empty.elim, words := fun b => b.elim }

private abbrev emptyO₀ : OpSig Empty :=
  { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }

private abbrev emptyOI₀ : OpsInterp emptyS₀ emptyO₀ :=
  { eval := fun o => o.elim }

private abbrev emptyBRep {w : ℕ} : BaseRepr emptyS₀ w :=
  { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
    unique := fun {b} => b.elim }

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

private abbrev boolS₀ : SortInterp Unit :=
  { den := fun _ => Bool, words := fun _ _ => 1 }

private abbrev boolO₀ : OpSig Unit :=
  { Op := Bool, dom := fun _ => .prod (.base ()) (.base ()), cod := fun _ => .bool,
    cost := fun _ => 1 }

private abbrev boolOI₀ : OpsInterp boolS₀ boolO₀ :=
  { eval := fun isLt p => if isLt then (!p.1 && p.2) else (p.1 == p.2) }

private abbrev boolBRep : BaseRepr boolS₀ 16 where
  Rep _ _ _ b ptr := ptr = if b then 1 else 0
  fits { _ _ _ b _ } h := by cases b <;> subst h <;> decide
  frame _ h := h
  unique { _ _ _ b₁ b₂ _ } h₁ h₂ := by cases b₁ <;> cases b₂ <;> simp_all

private abbrev boolEqE : Expr boolO₀ [.base (), .base ()] .bool :=
  .op false (.pair .v0 .v1)

private abbrev boolLtE : Expr boolO₀ [.base (), .base ()] .bool :=
  .op true (.pair .v0 .v1)

private theorem boolLawfulOrd : LawfulMapOrd boolOI₀ boolEqE boolLtE where
  eq_refl a := by cases a <;> rfl
  eq_symm a b := by cases a <;> cases b <;> rfl
  eq_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_irrefl a := by cases a <;> rfl
  lt_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_congr_left a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_congr_right a b c := by
    cases a <;> cases b <;> cases c <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]
  trichotomy a b := by
    cases a <;> cases b <;> simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]

private def boolOrdRealization : OrdRealization boolOI₀ boolBRep boolEqE boolLtE 8 where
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
  eq_exec x a b _ _ hone _ _ _ ha hb _ := by
    cases a <;> cases b <;> simp only [ValRep, Fin.isValue] at ha hb
    · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
        Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
        by simp [hone, boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
        Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
        by simp [hone, boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
  lt_exec x a b _ _ hone _ _ _ ha hb _ := by
    cases a <;> cases b <;> simp only [ValRep, Fin.isValue] at ha hb
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 (x.regs 4), ((Exec.branch_pos (by simp [Cond.Holds, ha, hb])
        Exec.copy).within).mono (by omega), PrefixFrame.refl le_rfl, le_rfl,
        by simp [hone, boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩
    · exact ⟨x.set 2 0, ((Exec.branch_neg (by simp [Cond.Holds, ha, hb])
        (Exec.const (fits_zero 16))).within).mono (by omega), PrefixFrame.refl le_rfl,
        le_rfl, by simp [boolOI₀, Expr.eval, Expr.v0, Expr.v1, Env.get]⟩

/-! ## 1. Computed `MapAVL.get` Evaluation and Unordered Boundary Counterexample -/

/-- Computed `MapAVL.get` hit (`12 ↦ some 120`) and miss (`99 ↦ none`) on a 6-node balanced tree,
together with an unordered tree `tBad` on which `get` misses key `20` while `mapLookup` finds
`some 200`, demonstrating that `Ordered` is necessary for `Ordered.get_eq_mapLookup`. -/
example :
    let eqE := (MapKeyOrd.nat emptyO₀).eqE
    let ltE := (MapKeyOrd.nat emptyO₀).ltE
    let leaf (k v : ℕ) : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (k, v) 1 .nil .nil
    let t : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (15, 150) 3 (.node (10, 100) 2 (leaf 5 50) (leaf 12 120))
        (.node (20, 200) 2 .nil (leaf 30 300))
    let tBad : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (10, 100) 2 (leaf 20 200) .nil
    t.get emptyOI₀ eqE ltE 12 = some 120 ∧
      t.get emptyOI₀ eqE ltE 99 = none ∧
      ¬tBad.Ordered emptyOI₀ ltE ∧
      tBad.get emptyOI₀ eqE ltE 20 = none ∧
      mapLookup (v := .nat) emptyOI₀ eqE tBad.toList 20 = some 200 := by
  intro eqE ltE leaf t tBad
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · intro h
    simp [tBad, leaf, MapAVL.Ordered, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get] at h
  · simp [tBad, leaf, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]

/-! ## 2. Proof-Level `MapAVL.Rep.to_valRep`, `ValRep (.map)`, and `mGet_execWithin` -/

/-- Verify `ValRep (.map 3 .nat .nat)` at address `22` via `MapAVL.Rep.to_valRep` and exercise the
public `mGet_execWithin` certificate (`10 ↦ some 100`) together with `PrefixFrame`. -/
example :
    let BRep : BaseRepr emptyS₀ 16 := emptyBRep
    let R := natOrdRealization emptyOI₀ BRep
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
  intro BRep R mem₀
  let eqE := (MapKeyOrd.nat emptyO₀).eqE
  let ltE := (MapKeyOrd.nat emptyO₀).ltE
  let hord : LawfulMapOrd emptyOI₀ eqE ltE := LawfulMapOrd.nat emptyOI₀
  let t₁ : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) := .node (10, 100) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 28 mem₀ (ValRep BRep 28 mem₀ .nat) (ValRep BRep 28 mem₀ .nat)
      t₁ 22 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid emptyOI₀ ltE := ⟨by simp [t₁, MapAVL.Ordered],
    by simp [t₁, AVLTree.HeightConsistent], by simp [t₁, AVLTree.Balanced]⟩
  have hval : ValRep BRep 28 mem₀ (.map 3 .nat .nat) [(10, 100)] 22 :=
    ht₁Rep.to_valRep hord ht₁V.1 (by decide)
  have ht₁Keys : ∀ p ∈ t₁.toList, (Ty.nat).Fits emptyS₀ 8 p.1 := fun p hp => by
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
  have hl : mapLookup (v := .nat) emptyOI₀ eqE t₁.toList 10 = some 100 := by
    simp [t₁, eqE, mapLookup, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨hval, y, hy, hext, hl ▸ hOpt⟩

/-! ## 3. Concrete `#guard` Evaluation of `mGetCode` -/

private def natMGetCode : Code .standard 16 :=
  mGetCode (natOrdRealization emptyOI₀ (emptyBRep (w := 16))).toOrdCode

private def singleMem : ℕ → ℕ
  | 16 => 20 | 17 => 200 | 20 => 1 | 21 => 1 | _ => 0

private def threeNodeMem : ℕ → ℕ
  | 10 => 5 | 11 => 50 | 14 => 1 | 15 => 1
  | 16 => 20 | 17 => 200 | 20 => 1 | 21 => 1
  | 22 => 10 | 23 => 100 | 24 => 10 | 25 => 16 | 26 => 2 | 27 => 3
  | _ => 0

private def mkMGetData (mem : ℕ → ℕ) (root key : ℕ) : Data 16 :=
  ⟨![28, 0, root, key, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

-- Empty root (`0`): misses immediately within 10 instructions, returns `0` (`none`).
#guard (natMGetCode.eval 16 0 (mkMGetData singleMem 0 20)).map
  (fun p => (decide (p.2 ≤ 10), p.1.regs 0, p.1.regs 1)) == some (true, 28, 0)

-- Singleton (`20 ↦ 200` at address `16`): hits and allocates `[28 ↦ 200]` (`some 200`).
#guard (natMGetCode.eval 16 2 (mkMGetData singleMem 16 20)).map
  (fun p => (decide (p.2 ≤ 40), p.1.regs 0, p.1.regs 1, p.1.mem (p.1.regs 1))) ==
  some (true, 29, 28, 200)

-- 3-node balanced arena: left hit (`5 ↦ 50`), right hit (`20 ↦ 200`), and miss (`15 ↦ none`).
#guard (natMGetCode.eval 16 3 (mkMGetData threeNodeMem 22 5)).map
  (fun p => (decide (p.2 ≤ 100), p.1.regs 0, p.1.regs 1, p.1.mem 28)) ==
  some (true, 29, 28, 50)
#guard (natMGetCode.eval 16 3 (mkMGetData threeNodeMem 22 20)).map
  (fun p => (decide (p.2 ≤ 100), p.1.regs 0, p.1.regs 1, p.1.mem 28)) ==
  some (true, 29, 28, 200)
#guard (natMGetCode.eval 16 3 (mkMGetData threeNodeMem 22 15)).map
  (fun p => (decide (p.2 ≤ 100), p.1.regs 0, p.1.regs 1)) ==
  some (true, 28, 0)

/-! ## 4. Opaque Base Sort (`Bool` under `.base ()` with Custom `OrdRealization`) -/

/-- Instantiate `mGet_execWithin` over the opaque `Bool` base sort with `boolOrdRealization`,
verifying both lookup hit (`true ↦ some 42`) and miss (`false ↦ none`). -/
example :
    ∃ (gHit gMiss : Data 19),
      ExecWithin 16 (mGetCode boolOrdRealization.toOrdCode)
        ⟨![20, 0, 10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          fun a => match a with
            | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0⟩ gHit
        (mGetTimeBudget 2 boolOrdRealization.eqTime boolOrdRealization.ltTime) ∧
      ValRep boolBRep (gHit.regs (mGetHpReg 8)) gHit.mem (.opt .nat) (some 42)
        (gHit.regs (mGetResReg 8)) ∧
      ExecWithin 16 (mGetCode boolOrdRealization.toOrdCode)
        ⟨![20, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          fun a => match a with
            | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0⟩ gMiss
        (mGetTimeBudget 2 boolOrdRealization.eqTime boolOrdRealization.ltTime) ∧
      ValRep boolBRep (gMiss.regs (mGetHpReg 8)) gMiss.mem (.opt .nat) none
        (gMiss.regs (mGetResReg 8)) := by
  let mem₀ : ℕ → ℕ := fun a => match a with
    | 10 => 1 | 11 => 42 | 14 => 1 | 15 => 1 | _ => 0
  let t₁ : MapAVL ((Ty.base ()).denote boolS₀) (Ty.nat.denote boolS₀) :=
    .node (true, 42) 1 .nil .nil
  have ht₁Rep : MapAVL.Rep 16 20 mem₀ (ValRep boolBRep 20 mem₀ (.base ()))
      (ValRep boolBRep 20 mem₀ .nat) t₁ 10 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) rfl ⟨rfl, by decide⟩ .nil .nil
  have ht₁V : t₁.Valid boolOI₀ boolLtE := ⟨by
    simp [t₁, MapAVL.Ordered], by simp [t₁, AVLTree.HeightConsistent],
    by simp [t₁, AVLTree.Balanced]⟩
  have hSp :
      Fits 16 (20 + mGetSpaceBudget 2 boolOrdRealization.eqSpace boolOrdRealization.ltSpace) := by
    simp only [mGetSpaceBudget, boolOrdRealization]; decide
  obtain ⟨gHit, hgHit, -, -, hOptHit⟩ := mGet_execWithin (cap := 2) (W := 1) (v := .nat)
    boolOrdRealization boolLawfulOrd true ht₁V (by decide)
    ⟨![20, 0, 10, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by simp [Ty.Fits])
    (fun p hp => by simp [t₁] at hp; simp [Ty.Fits]) hSp rfl ht₁Rep
  obtain ⟨gMiss, hgMiss, -, -, hOptMiss⟩ := mGet_execWithin (cap := 2) (W := 1) (v := .nat)
    boolOrdRealization boolLawfulOrd false ht₁V (by decide)
    ⟨![20, 0, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem₀⟩
    (by decide) rfl rfl (by decide) (by simp [Ty.Fits])
    (fun p hp => by simp [t₁] at hp; simp [Ty.Fits]) hSp rfl ht₁Rep
  have hlHit : mapLookup (v := .nat) boolOI₀ boolEqE t₁.toList true = some 42 := by
    simp [t₁, boolOI₀, mapLookup, Expr.eval, Expr.v0, Expr.v1, Env.get]
  have hlMiss : mapLookup (v := .nat) boolOI₀ boolEqE t₁.toList false = none := by
    simp [t₁, boolOI₀, mapLookup, Expr.eval, Expr.v0, Expr.v1, Env.get]
  exact ⟨gHit, gMiss, hgHit, hlHit ▸ hOptHit, hgMiss, hlMiss ▸ hOptMiss⟩

/-! ## 5. Pure `MapAVL.ZipperFrame`, `rebuildBalance`, and `rebuildBalance_spec` -/

/-- Right rotation and left-right double rotation via `MapAVL.rebuildBalance` with
`MapAVL.ZipperFrame`, plus the logarithmic height bound `height_le_two_mul_bitLength`. -/
example :
    let leaf (k v : ℕ) : MapAVL ℕ ℕ := .node (k, v) 1 .nil .nil
    let t10 : MapAVL ℕ ℕ := .node (10, 100) 2 (leaf 5 50) (leaf 20 200)
    let tBal : MapAVL ℕ ℕ :=
      MapAVL.rebuildBalance [⟨10, 100, false, .nil⟩, ⟨20, 200, false, .nil⟩] (leaf 5 50)
    let dbl : MapAVL ℕ ℕ :=
      MapAVL.rebuildBalance
        [⟨15, 150, false, .nil⟩, ⟨10, 100, true, leaf 5 50⟩, ⟨20, 200, false, leaf 30 300⟩]
        (leaf 12 120)
    tBal = t10 ∧
      dbl = .node (15, 150) 3 (.node (10, 100) 2 (leaf 5 50) (leaf 12 120))
        (.node (20, 200) 2 .nil (leaf 30 300)) ∧
      dbl.cachedHeight ≤ 2 * RAM.bitLength 6 := by
  intro leaf t10 tBal dbl
  have h1 : tBal = t10 := rfl
  have h2 : dbl = .node (15, 150) 3 (.node (10, 100) 2 (leaf 5 50) (leaf 12 120))
      (.node (20, 200) 2 .nil (leaf 30 300)) := rfl
  have hhc : dbl.HeightConsistent := by rw [h2]; simp [leaf, AVLTree.HeightConsistent]
  have hbal : dbl.Balanced := by rw [h2]; simp [leaf, AVLTree.Balanced]
  have hsz : dbl.numNodes ≤ 6 := by rw [h2]; simp [leaf]
  exact ⟨h1, h2, MapAVL.height_le_two_mul_bitLength hhc hbal hsz⟩

/-- Non-vacuity witness for `MapAVL.rebuildBalance_spec` inserting `5 ↦ 50` along a 2-frame
zipper over `origRoot = [10 ↦ 100, 20 ↦ 200]`, producing a valid 3-node balanced tree. -/
example :
    let eqE := (MapKeyOrd.nat emptyO₀).eqE
    let ltE := (MapKeyOrd.nat emptyO₀).ltE
    let leaf (k v : ℕ) : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (k, v) 1 .nil .nil
    let origRoot : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
      .node (20, 200) 2 (leaf 10 100) .nil
    let stack : List (MapAVL.ZipperFrame (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀)) :=
      [⟨10, 100, false, .nil⟩, ⟨20, 200, false, .nil⟩]
    let res := MapAVL.rebuildBalance stack (leaf 5 50)
    res.Valid emptyOI₀ ltE ∧ res.numNodes = origRoot.numNodes + 1 ∧
      MapEquiv (v := .nat) emptyOI₀ eqE res.toList
        (mSetVal (v := .nat) emptyOI₀ 3 eqE origRoot.toList 5 50) := by
  intro eqE ltE leaf origRoot stack res
  have hord : LawfulMapOrd emptyOI₀ eqE ltE := LawfulMapOrd.nat emptyOI₀
  have hp1 : (MapAVL.parentTree (⟨(10 : ℕ), (100 : ℕ), false, .nil⟩) .nil).Valid
      emptyOI₀ (v := .nat) ltE := ⟨by
    simp [MapAVL.parentTree, AVLTree.mkNode, MapAVL.Ordered],
    by simp [MapAVL.parentTree, AVLTree.mkNode, AVLTree.HeightConsistent],
    by simp [MapAVL.parentTree, AVLTree.mkNode, AVLTree.Balanced]⟩
  have horig : origRoot.Valid emptyOI₀ ltE := ⟨by
    simp [origRoot, leaf, MapAVL.Ordered, ltE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get],
    by simp [origRoot, leaf, AVLTree.HeightConsistent],
    by simp [origRoot, leaf, AVLTree.Balanced]⟩
  have hz : MapAVL.ZipperValid emptyOI₀ ltE 5 stack .nil origRoot :=
    ⟨hp1, rfl, horig, rfl, rfl⟩
  have hnewV : (leaf 5 50).Valid emptyOI₀ ltE := ⟨by
    simp [leaf, MapAVL.Ordered], by simp [leaf, AVLTree.HeightConsistent],
    by simp [leaf, AVLTree.Balanced]⟩
  let emp : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) := .nil
  have hget : ∀ x : ℕ, (leaf 5 50).get emptyOI₀ eqE ltE x =
      if eqE.eval emptyOI₀ (.cons x (.cons 5 .nil)) then some 50
      else emp.get emptyOI₀ eqE ltE x := by
    intro x
    simp only [leaf, emp, MapAVL.get, eqE, MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get,
      decide_eq_true_eq]
    by_cases hx : x = 5
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  exact MapAVL.rebuildBalance_spec hord (cap := 3) (δ := 1) 5 50 hz horig (by decide) hnewV rfl
    (by decide) (by decide) (fun p hp => Or.inl (by
      simp only [leaf, MapAVL.toList_node, MapAVL.toList_nil, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl; rfl)) hget (Or.inr (by decide))

/-! ## 6. `balanceCode_execWithin` Witness and Concrete `#guard` Rotation Checks -/

/-- Execute `balanceCode_execWithin` directly on a pre-allocated 2-node left-heavy arena
(`10 ↦ 100` at `16` with left child `5 ↦ 50` at `10`) and root `(20, 200)`, verifying single
right rotation to root `10 ↦ 100` within `168` instructions and `18` arena words. -/
example :
    let mem₀ : ℕ → ℕ := fun a => match a with
      | 10 => 5 | 11 => 50 | 14 => 1 | 15 => 1
      | 16 => 10 | 17 => 100 | 18 => 10 | 20 => 2 | 21 => 2
      | _ => 0
    let x₀ : Data 24 := ⟨fun i => match i.val with
      | 0 => 22 | 3 => 1 | 4 => 20 | 5 => 200 | 6 => 16 | _ => 0, mem₀⟩
    ∃ y, ExecWithin 16 balanceCode x₀ y 168 ∧
      y.regs 0 ≤ 40 ∧
      PrefixFrame 22 22 (y.regs 0) mem₀ y.mem ∧
      y.mem (y.regs 1) = 10 ∧
      y.mem (y.regs 1 + 4) = 2 ∧
      y.mem (y.regs 1 + 5) = 3 := by
  intro mem₀ x₀
  let BRep : BaseRepr emptyS₀ 16 := emptyBRep
  let leaf : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) := .node (5, 50) 1 .nil .nil
  let lTree : MapAVL (Ty.nat.denote emptyS₀) (Ty.nat.denote emptyS₀) :=
    .node (10, 100) 2 leaf .nil
  have hLeaf : MapAVL.Rep 16 22 mem₀ (ValRep BRep 22 mem₀ .nat) (ValRep BRep 22 mem₀ .nat)
      leaf 10 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have hlRep : MapAVL.Rep 16 22 mem₀ (ValRep BRep 22 mem₀ .nat) (ValRep BRep 22 mem₀ .nat)
      lTree 16 :=
    .node (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by intro j; fin_cases j <;> decide) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ hLeaf .nil
  obtain ⟨y, hy, hy0, hext, hrep⟩ := balanceCode_execWithin (BRep := BRep)
    (k := .nat) (v := .nat) (k₀ := 20) (v₀ := 200) (l := lTree) (rT := .nil)
    x₀ (by decide) rfl rfl (by decide) (by decide)
    (by simp [lTree, leaf, AVLTree.HeightConsistent]) trivial
    ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ hlRep .nil
  have hrot : AVLTree.balance (20, 200) lTree .nil =
      .node (10, 100) 2 leaf (.node (20, 200) 1 .nil .nil) := rfl
  rw [hrot] at hrep
  cases hrep with
  | node _ _ _ _ _ _ hcell hk _ _ _ =>
    have h0 := hcell 0
    simp only [Block.read, Fin.val_zero, Nat.add_zero] at h0
    have h4 : y.mem (y.regs 1 + 4) = 2 := by simpa [Block.Realizes, Block.read] using hcell 4
    have h5 : y.mem (y.regs 1 + 5) = 3 := by
      simpa [Block.Realizes, Block.read, leaf] using hcell 5
    exact ⟨y, hy, hy0, hext, by rw [h0, hk.1]; rfl, h4, h5⟩

private def mkBalInput (mem : ℕ → ℕ) (k v lPtr rPtr : ℕ) : Data 24 :=
  ⟨fun i => match i.val with
    | 0 => 22 | 3 => 1 | 4 => k | 5 => v | 6 => lPtr | 7 => rPtr | _ => 0, mem⟩

private def balSummary (res : Option (Data 24 × ℕ)) :
    Option (Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  res.map fun (y, t) =>
    let r := y.regs 1
    (decide (t ≤ 168), y.regs 0, r, y.mem r, y.mem (r + 1), y.mem (r + 4), y.mem (r + 5))

-- Balanced fork: `(20, 200)` with leaves `10 ↦ 100` (at `10`) and `30 ↦ 300` (at `16`).
private def forkMem : ℕ → ℕ
  | 10 => 10 | 11 => 100 | 14 => 1 | 15 => 1
  | 16 => 30 | 17 => 300 | 20 => 1 | 21 => 1
  | _ => 0

#guard balSummary (balanceCode.eval 16 0 (mkBalInput forkMem 20 200 10 16)) ==
  some (true, 28, 22, 20, 200, 2, 3)

-- Single right rotation (LL): `(30, 300)` with left `10 ↦ 100` (left `5 ↦ 50` at `10`) and `.nil`.
private def llMem : ℕ → ℕ
  | 10 => 5 | 11 => 50 | 14 => 1 | 15 => 1
  | 16 => 10 | 17 => 100 | 18 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard balSummary (balanceCode.eval 16 0 (mkBalInput llMem 30 300 16 0)) ==
  some (true, 34, 28, 10, 100, 2, 3)

-- Single left rotation (RR): `(10, 100)` with `.nil` and right `30 ↦ 300` (right `40 ↦ 400`).
private def rrMem : ℕ → ℕ
  | 10 => 40 | 11 => 400 | 14 => 1 | 15 => 1
  | 16 => 30 | 17 => 300 | 19 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard balSummary (balanceCode.eval 16 0 (mkBalInput rrMem 10 100 0 16)) ==
  some (true, 34, 28, 30, 300, 2, 3)

-- Left-right double rotation (LR): `(30, 300)` with left `10 ↦ 100` (right `20 ↦ 200` at `10`).
private def lrMem : ℕ → ℕ
  | 10 => 20 | 11 => 200 | 14 => 1 | 15 => 1
  | 16 => 10 | 17 => 100 | 19 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard balSummary (balanceCode.eval 16 0 (mkBalInput lrMem 30 300 16 0)) ==
  some (true, 40, 34, 20, 200, 2, 3)

-- Right-left double rotation (RL): `(10, 100)` with right `30 ↦ 300` (left `20 ↦ 200` at `10`).
private def rlMem : ℕ → ℕ
  | 10 => 20 | 11 => 200 | 14 => 1 | 15 => 1
  | 16 => 30 | 17 => 300 | 18 => 10 | 20 => 2 | 21 => 2
  | _ => 0

#guard balSummary (balanceCode.eval 16 0 (mkBalInput rlMem 10 100 0 16)) ==
  some (true, 40, 34, 20, 200, 2, 3)
