/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Client tests for `FO(DTC)`, `FO(TC)`, `FO(LFP)`, and `FO(PFP)` embeddings into `L^k_{∞ω}`

Concrete witnesses exercising `CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding`:
* nullary (`m = 0`) stabilizing vs oscillating `FO(PFP)` sentences with syntax-determined width `0`,
  evaluated directly on the empty structure `Empty`;
* checked `FO(LFP)` unary reachability translated into `L^k_{∞ω}` on a concrete 3-vertex directed
  path `0 → 1 → 2` (positive `(0, 2)` and negative `(2, 0)` witnesses);
* `FO(TC)` width-`0` boundary on `Empty` and explicit variable budget (`5` variables for unary
  reachability with `2` free variables);
* `FO(DTC)` vs `FO(TC)` separation through `DTC.toInfinitary` / `TC.toInfinitary`: `(0, 2)` holds
  under `DTC` on the deterministic path `0 → 1 → 2`, fails under `DTC` on the branching fork
  `0 → 1, 0 → 2`, and holds under `TC` on the same fork;
* infinite pebble-game invariance (`PebbleWinsForever.realize_{pfp,lfp,tc,dtc}_iff`) showing that
  closed `Language.empty` sentences of width `k` cannot separate `Fin (k + 1)` from `Fin (k + 2)`.
-/

open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.OperatorEmbedding

/-! ### 1. Nullary `FO(PFP)` on `Empty`: stabilizing vs oscillating witnesses -/

/-- Nullary `FO(PFP)` sentences have width `0`, so `toInfinitarySentence` evaluates even on `Empty`,
separating a stabilizing fixed point (`⊤`) from an oscillating non-stabilizing one (`⊥`). -/
example :
    letI : Language.empty.Structure Empty := Language.emptyStructure
    let pfpTrue : PFP.Formula Language.empty [] Empty :=
      PFP.pfp (.neg (.ofFO ⊥)) Fin.elim0
    let pfpOsc : PFP.Formula Language.empty [] Empty :=
      PFP.pfp (.neg (.rel .here Fin.elim0)) Fin.elim0
    PFP.infinitaryWidth pfpTrue 0 = 0 ∧
    PFP.infinitaryWidth pfpOsc 0 = 0 ∧
    (PFP.toInfinitarySentence.{0} pfpTrue).Realize (M := Empty) (fun i =>
      Fin.elim0 (i.cast (by simp [pfpTrue, PFP.infinitaryWidth, PFP.pfp]))) ∧
    ¬ (PFP.toInfinitarySentence.{0} pfpOsc).Realize (M := Empty) (fun i =>
      Fin.elim0 (i.cast (by simp [pfpOsc, PFP.infinitaryWidth, PFP.pfp]))) := by
  let _ : Language.empty.Structure Empty := Language.emptyStructure
  intro pfpTrue pfpOsc
  refine ⟨by simp [pfpTrue, PFP.infinitaryWidth, PFP.pfp],
    by simp [pfpOsc, PFP.infinitaryWidth, PFP.pfp], ?_, ?_⟩
  · rw [PFP.realize_toInfinitarySentence, PFP.realize_pfp]
    refine ⟨1, ?_, ?_⟩
    · ext x
      simp [PFP.step]
    · simp [PFP.step]
  · rw [PFP.realize_toInfinitarySentence, PFP.realize_pfp]
    rintro ⟨t, hfix, _⟩
    have hmem := congrArg (Fin.elim0 ∈ ·) hfix
    rw [Function.iterate_succ_apply'] at hmem
    simp only [PFP.step, Set.mem_ofPred_eq, Operator.Formula.realize_neg,
      Operator.Formula.realize_rel, ScopedEnv.cons_here] at hmem
    rw [Subsingleton.elim (fun i : Fin 0 =>
      Term.realize (Sum.elim Empty.elim Fin.elim0) (Fin.elim0 i)) Fin.elim0] at hmem
    exact iff_not_self (iff_of_eq hmem.symm)

/-! ### 2. Checked `FO(LFP)` reachability on the 3-vertex directed path `0 → 1 → 2` -/

/-- `FO(LFP)` unary reachability translated via `LFP.toInfinitary` holds on `(0, 2)` and fails on
`(2, 0)` in the directed 3-vertex path `0 → 1 → 2`. -/
example :
    letI : Language.graph.Structure (Fin 3) :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun {_} r v =>
          match r with
          | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 2) }
    let bodyRaw : LFP.RawFormula Language.graph [1] (Fin 2 ⊕ Fin 1) :=
      .disj
        (.ofFO (Term.equal (.var (.inr 0)) (.var (.inl 0))))
        (.ex (.conj
          (.rel .here ![.var none])
          (.ofFO (Language.adj.formula₂ (.var none) (.var (some (.inr 0)))))))
    let body : LFP.Formula Language.graph [1] (Fin 2 ⊕ Fin 1) := ⟨bodyRaw, by decide⟩
    let reachLFP : LFP.Formula Language.graph [] (Fin 2) :=
      LFP.Formula.lfp body (by decide) ![.var 1]
    (LFP.toInfinitary.{0} reachLFP).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) ∧
    ¬ (LFP.toInfinitary.{0} reachLFP).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (2 : Fin 3) else 0) := by
  let str : Language.graph.Structure (Fin 3) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {_} r v =>
        match r with
        | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 2) }
  intro bodyRaw body reachLFP
  have hpos : LFP.Positive body.val := by decide
  constructor
  · rw [LFP.realize_toInfinitary]
    change (LFP.lfp bodyRaw ![.var 1]).Realize LFP.interpretation ScopedEnv.empty _
    rw [LFP.realize_lfp bodyRaw hpos]
    set v : Fin 2 → Fin 3 := fun j => if j.val = 0 then (0 : Fin 3) else 2
    have hstep : ∀ x : Fin 3, (x = 0 ∨ ∃ u : Fin 3,
        ![u] ∈ OrderHom.lfp (LFP.stepHom bodyRaw hpos ScopedEnv.empty v) ∧
        ((u = 0 ∧ x = 1) ∨ (u = 1 ∧ x = 2))) →
        ![x] ∈ OrderHom.lfp (LFP.stepHom bodyRaw hpos ScopedEnv.empty v) := by
      intro x hx
      rw [← LFP.step_lfp bodyRaw hpos]
      simp only [LFP.step, Set.mem_ofPred_eq, bodyRaw, Operator.Formula.realize_disj,
        Operator.Formula.realize_ex, Operator.Formula.realize_conj, Operator.Formula.realize_rel,
        Operator.Formula.realize_ofFO, ScopedEnv.cons_here, Formula.realize_equal,
        Formula.realize_rel₂]
      rcases hx with rfl | ⟨u, hu, hedge⟩
      · left
        simp [v]
      · right
        refine ⟨u, ?_, ?_⟩
        · convert hu using 1
          funext i
          fin_cases i
          rfl
        · exact hedge
    have h0 := hstep 0 (Or.inl rfl)
    have h1 := hstep 1 (Or.inr ⟨0, h0, Or.inl ⟨rfl, rfl⟩⟩)
    have h2 := hstep 2 (Or.inr ⟨1, h1, Or.inr ⟨rfl, rfl⟩⟩)
    convert h2 using 1
    funext i
    fin_cases i
    rfl
  · rw [LFP.realize_toInfinitary]
    change ¬ (LFP.lfp bodyRaw ![.var 1]).Realize LFP.interpretation ScopedEnv.empty _
    rw [LFP.realize_lfp bodyRaw hpos]
    intro hmem
    have hle := LFP.lfp_le bodyRaw hpos ScopedEnv.empty
      (fun j : Fin 2 => if j.val = 0 then (2 : Fin 3) else 0)
      (R := {xs : Fin 1 → Fin 3 | xs 0 = 2}) (by
        intro xs hxs
        simp only [LFP.step, Set.mem_ofPred_eq, bodyRaw, Operator.Formula.realize_disj,
          Operator.Formula.realize_ex, Operator.Formula.realize_conj, Operator.Formula.realize_rel,
          Operator.Formula.realize_ofFO, ScopedEnv.cons_here, Formula.realize_equal,
          Formula.realize_rel₂] at hxs
        rcases hxs with heq | ⟨u, hu, hedge⟩
        · simpa using heq
        · simp only [Matrix.cons_val_zero, Term.realize_var] at hu
          change u = 2 at hu
          change (u = 0 ∧ xs 0 = 1) ∨ (u = 1 ∧ xs 0 = 2) at hedge
          rw [hu] at hedge
          rcases hedge with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide))
    have h02 : (0 : Fin 3) = 2 := hle hmem
    exact absurd h02 (by decide)

/-! ### 3. `FO(TC)` and `FO(DTC)`: width-`0` boundary and path-vs-fork separation -/

/-- Width-`0` `FO(TC)` boundary on `Empty` (width `0`, realizes `⊤`) and concrete width `5` for
binary reachability with `2` free variables (`base + 3 * 1 = 5`). -/
example :
    let tcZero : Operator.Formula Language.graph TC.shape [] Empty :=
      TC.tc (k := 0) (.ofFO ⊥) Fin.elim0
    let tcReach : Operator.Formula Language.graph TC.shape [] (Fin 2) :=
      TC.tc (k := 1)
        (.ofFO (Language.adj.formula₂ (.var (.inr 0)) (.var (.inr 1))))
        ![.var 0, .var 1]
    letI : Language.graph.Structure Empty :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun _ _ => False }
    TC.infinitaryWidth tcZero 0 = 0 ∧
    TC.infinitaryWidth tcReach 2 = 5 ∧
    (TC.toInfinitarySentence.{0} tcZero).Realize (M := Empty)
      (fun i => Fin.elim0 (i.cast (by simp [tcZero, TC.infinitaryWidth, TC.tc]))) := by
  intro tcZero tcReach
  let _ : Language.graph.Structure Empty :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun _ _ => False }
  refine ⟨by simp [tcZero, TC.infinitaryWidth, TC.tc],
    by simp [tcReach, TC.infinitaryWidth, TC.tc, TC.shape, Relations.formula₂,
      Relations.formula], ?_⟩
  rw [TC.realize_toInfinitarySentence]
  change Relation.ReflTransGen _ _ _
  exact (congrArg (Relation.ReflTransGen _ _) (Subsingleton.elim _ _)).mp
    Relation.ReflTransGen.refl

/-- On the deterministic path `0 → 1 → 2`, `DTC.toInfinitary` realizes `(0, 2)`. -/
example :
    let tcReach : Operator.Formula Language.graph TC.shape [] (Fin 2) :=
      TC.tc (k := 1)
        (.ofFO (Language.adj.formula₂ (.var (.inr 0)) (.var (.inr 1))))
        ![.var 0, .var 1]
    letI : Language.graph.Structure (Fin 3) :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun {_} r v =>
          match r with
          | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 2) }
    (DTC.toInfinitary.{0} tcReach).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) := by
  intro tcReach
  let str : Language.graph.Structure (Fin 3) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {_} r v =>
        match r with
        | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 2) }
  rw [DTC.realize_toInfinitary, DTC.realize_tc]
  have hl : (fun i : Fin 1 => Term.realize (L := Language.graph)
      (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
      (TC.left (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![0] := by
    funext i
    fin_cases i
    rfl
  have hr : (fun i : Fin 1 => Term.realize (L := Language.graph)
      (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
      (TC.right (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![2] := by
    funext i
    fin_cases i
    rfl
  rw [hl, hr]
  refine Relation.ReflTransGen.head (b := ![1]) ?_
    (Relation.ReflTransGen.head (b := ![2]) ?_ Relation.ReflTransGen.refl)
  · refine ⟨?_, fun y hy => ?_⟩
    · simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr]
      exact Or.inl ⟨rfl, rfl⟩
    · funext i
      fin_cases i
      simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr] at hy
      change (0 = 0 ∧ y 0 = 1) ∨ (0 = 1 ∧ y 0 = 2) at hy
      rcases hy with ⟨_, h1⟩ | ⟨h0, _⟩
      · exact h1
      · exact absurd h0 (by decide)
  · refine ⟨?_, fun y hy => ?_⟩
    · simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr]
      exact Or.inr ⟨rfl, rfl⟩
    · funext i
      fin_cases i
      simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr] at hy
      change (1 = 0 ∧ y 0 = 1) ∨ (1 = 1 ∧ y 0 = 2) at hy
      rcases hy with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · exact h2

/-- On the branching fork `0 → 1, 0 → 2`, `TC.toInfinitary` realizes `(0, 2)` whereas
`DTC.toInfinitary` does not. -/
example :
    let tcReach : Operator.Formula Language.graph TC.shape [] (Fin 2) :=
      TC.tc (k := 1)
        (.ofFO (Language.adj.formula₂ (.var (.inr 0)) (.var (.inr 1))))
        ![.var 0, .var 1]
    letI : Language.graph.Structure (Fin 3) :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun {_} r v =>
          match r with
          | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 2) }
    (TC.toInfinitary.{0} tcReach).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) ∧
    ¬ (DTC.toInfinitary.{0} tcReach).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) := by
  intro tcReach
  let str : Language.graph.Structure (Fin 3) :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {_} r v =>
        match r with
        | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 2) }
  constructor
  · rw [TC.realize_toInfinitary, TC.realize_tc]
    refine Relation.ReflTransGen.single ?_
    simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, TC.left, TC.right,
      Term.realize_var, Sum.elim_inr]
    exact Or.inr ⟨rfl, rfl⟩
  · rw [DTC.realize_toInfinitary, DTC.realize_tc]
    have hl : (fun i : Fin 1 => Term.realize (L := Language.graph)
        (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
        (TC.left (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![0] := by
      funext i
      fin_cases i
      rfl
    have hr : (fun i : Fin 1 => Term.realize (L := Language.graph)
        (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
        (TC.right (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![2] := by
      funext i
      fin_cases i
      rfl
    rw [hl, hr]
    intro hreach
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨b, hstep, _⟩
    · have h02 : (0 : Fin 3) = 2 := congrFun heq 0
      exact absurd h02 (by decide)
    · have h1 : ![1] = b := hstep.2 ![1] (by
        simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
          Sum.elim_inr]
        exact Or.inl ⟨rfl, rfl⟩)
      have h2 : ![2] = b := hstep.2 ![2] (by
        simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
          Sum.elim_inr]
        exact Or.inr ⟨rfl, rfl⟩)
      have h12 : (1 : Fin 3) = 2 := congrFun (h1.trans h2.symm) 0
      exact absurd h12 (by decide)

/-! ### 4. Pebble-game invariance across `FO(PFP)`, `FO(LFP)`, `FO(TC)`, and `FO(DTC)` -/

/-- No closed `FO(PFP)`, `FO(LFP)`, `FO(TC)`, or `FO(DTC)` sentence over `Language.empty` of
width `k` can distinguish `Fin (k + 1)` from `Fin (k + 2)`. -/
example (φPFP : PFP.Formula Language.empty [] Empty) (φLFP : LFP.Formula Language.empty [] Empty)
    (φTC : Operator.Formula Language.empty TC.shape [] Empty)
    (φDTC : Operator.Formula Language.empty TC.shape [] Empty) :
    letI {M : Type} : Language.empty.Structure M := Language.emptyStructure
    (φPFP.Realize (M := Fin (PFP.infinitaryWidth φPFP 0 + 1)) PFP.interpretation
        ScopedEnv.empty Empty.elim ↔
      φPFP.Realize (M := Fin (PFP.infinitaryWidth φPFP 0 + 2)) PFP.interpretation
        ScopedEnv.empty Empty.elim) ∧
    (φLFP.Realize (M := Fin (LFP.infinitaryWidth φLFP 0 + 1)) ScopedEnv.empty Empty.elim ↔
      φLFP.Realize (M := Fin (LFP.infinitaryWidth φLFP 0 + 2)) ScopedEnv.empty Empty.elim) ∧
    (φTC.Realize (M := Fin (TC.infinitaryWidth φTC 0 + 1)) TC.interpretation
        ScopedEnv.empty Empty.elim ↔
      φTC.Realize (M := Fin (TC.infinitaryWidth φTC 0 + 2)) TC.interpretation
        ScopedEnv.empty Empty.elim) ∧
    (φDTC.Realize (M := Fin (DTC.infinitaryWidth φDTC 0 + 1)) DTC.interpretation
        ScopedEnv.empty Empty.elim ↔
      φDTC.Realize (M := Fin (DTC.infinitaryWidth φDTC 0 + 2)) DTC.interpretation
        ScopedEnv.empty Empty.elim) := by
  let _ {M : Type} : Language.empty.Structure M := Language.emptyStructure
  exact ⟨(pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_pfp_iff,
    (pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_lfp_iff,
    (pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_tc_iff,
    (pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_dtc_iff⟩

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.OperatorEmbedding
