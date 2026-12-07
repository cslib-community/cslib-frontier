/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-! # Tests for `CNSPACE`, `CNL`, `CatStepSys` Euler-tour compression, and `CNL` reachability

Concrete class-inclusion checks (`CL ⊆ CNL`, `CL ⊆ coCNL`, `NL ⊆ CNL`), Euler-tour round-trip
and 1-bit-freeing block compression on a concrete 4-state catalytic step system.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.CNL

open Cslib.Complexity
open Cslib.Complexity.CatalyticStep

example : STCON ∈ CNL encSTCON :=
  NL_subset_CNL STCON.mem_NL

example : STCON ∈ coCNL encSTCON :=
  CL_subset_coCNL (NL_subset_CL STCON.mem_NL)

example {A : Set STCONInstance} (h : A ∈ CL encSTCON) : A ∈ CNL encSTCON :=
  CL_subset_CNL h

example :
    let toySys : CatStepSys 4 2 :=
      { isHalted := fun u => decide (u.val = 0)
        catPos := fun u => if u.val = 1 then 0 else 1
        nextClean := fun u sym =>
          match u.val, sym with
          | 1, some b => some (0, b)
          | 2, some b => some (0, b)
          | 3, some b => some (1, b)
          | _, _ => none }
    let e : CatStepSys.EulerCursor 4 2 := ⟨⟨some 1, fun i => decide (i.val = 0)⟩, true⟩
    toySys.eulerPrev (toySys.eulerNext e) = e ∧
      toySys.eulerNext (toySys.eulerPrev e) = e := by
  intro toySys e
  have hv : toySys.ValidNode e.node := by
    simp [toySys, CatStepSys.ValidNode, CatStepSys.step, e]
  exact ⟨toySys.eulerPrev_eulerNext e hv, toySys.eulerNext_eulerPrev e hv⟩

example (b : CatStepSys.CompBlock 2 2) (hb : b.tape = fun _ => false) :
    let toySys : CatStepSys 4 2 :=
      { isHalted := fun u => decide (u.val = 0)
        catPos := fun u => if u.val = 1 then 0 else 1
        nextClean := fun u sym =>
          match u.val, sym with
          | 1, some b => some (0, b)
          | 2, some b => some (0, b)
          | 3, some b => some (1, b)
          | _, _ => none }
    toySys.uncompressBlock 2 (toySys.compressBlock 2 b) = b ∧
      (toySys.compressBlock 2 b).topBit = false := by
  intro toySys
  let mkTape (b0 b1 : Bool) : Fin 2 → Bool := fun i => if i = 0 then b0 else b1
  let toyTape : Fin 2 → Bool := fun _ => false
  have hmem : ∀ (d : ℕ) (u : Fin 4) (b0 b1 : Bool),
      (toySys.parentIter d ⟨some u, mkTape b0 b1⟩).map (fun n => (n.clean, n.tape 0, n.tape 1)) =
        some (none, false, false) →
      toySys.inTree toyTape ⟨some u, mkTape b0 b1⟩ := by
    intro d u b0 b1 h
    refine ⟨d, ?_⟩
    cases hr : toySys.parentIter d ⟨some u, mkTape b0 b1⟩ with
    | none => simp [hr] at h
    | some n =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hc, h0, h1⟩ := h
      congr 1
      cases n with
      | mk cl tp =>
        simp only at hc h0 h1
        subst hc
        congr 1
        funext i
        fin_cases i <;> simp [toyTape, h0, h1]
  let toyNode : Fin 8 → {v : Fin 4 × (Fin 2 → Bool) // toySys.inTree toyTape ⟨some v.1, v.2⟩}
    | 0 => ⟨(0, mkTape false false), hmem 1 0 false false rfl⟩
    | 1 => ⟨(1, mkTape false false), hmem 2 1 false false rfl⟩
    | 2 => ⟨(1, mkTape true false), hmem 2 1 true false rfl⟩
    | 3 => ⟨(2, mkTape false false), hmem 2 2 false false rfl⟩
    | 4 => ⟨(2, mkTape false true), hmem 2 2 false true rfl⟩
    | 5 => ⟨(3, mkTape false false), hmem 3 3 false false rfl⟩
    | 6 => ⟨(3, mkTape false true), hmem 3 3 false true rfl⟩
    | 7 => ⟨(3, mkTape true false), hmem 3 3 true false rfl⟩
  have htree : 2 ^ (2 + 1) ≤ toySys.treeSize b.tape := by
    classical
    rw [hb, CatStepSys.treeSize_eq]
    have hinj : Function.Injective toyNode := by
      intro i j hij
      have hfst : (toyNode i).val.1 = (toyNode j).val.1 := congrArg (fun x => x.val.1) hij
      have h0 : (toyNode i).val.2 0 = (toyNode j).val.2 0 :=
        congrFun (congrArg (fun x => x.val.2) hij) 0
      have h1 : (toyNode i).val.2 1 = (toyNode j).val.2 1 :=
        congrFun (congrArg (fun x => x.val.2) hij) 1
      fin_cases i <;> fin_cases j <;> simp_all [toyNode, mkTape]
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Fintype.card_le_of_injective toyNode hinj
  exact ⟨toySys.uncompressBlock_compressBlock 2 (by decide) b htree,
    (toySys.compressBlock_injOn 2 (by decide)).2 b⟩

end CslibFrontierTests.Computability.Complexity.Classes.CatalyticSpace.CNL
