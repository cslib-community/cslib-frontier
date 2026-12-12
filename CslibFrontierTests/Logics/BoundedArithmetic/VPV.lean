/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Logics.BoundedArithmetic.VPV

/-!
# Tests for the Two-Sorted Bounded Arithmetic Theory `VPV`

Exercises the universal axioms of `VPV` (`fSE`, open `compStr`, open `minNum`, and truncated Cobham
`limRec`), `ℒ_A^2` polynomial term bounding, and `Sigma0BFormula.toOpen` quantifier elimination on
concrete formulas and inputs in `standardVPVModel` (across an explicit `module` import) and
arbitrary `VPVModel`s.
-/

open Cslib.Logic Cslib.Logic.BoundedArithmetic

namespace CslibFrontierTests.Logics.BoundedArithmetic.VPV

/-- In any `VPVModel`, `fSE(X, X) = |X|`, while any two strings differing at bit `0` have
`fSE(X, Y) = 0`. -/
example (M : VPVModel) (X : M.Str) : M.fSE X X = M.len X := by
  refine M.b7 _ _ (M.fSE_le X X) ?_
  rcases M.b10 (M.len X) (M.fSE X X) with h | h
  · exact h
  · by_cases heq : M.fSE X X = M.len X
    · exact heq ▸ h
    · exact absurd Iff.rfl (M.fSE_diff X X ⟨h, heq⟩)

example (M : VPVModel) (X Y : M.Str) (hX : M.bit X M.zero) (hY : ¬ M.bit Y M.zero) :
    M.fSE X Y = M.zero := by
  refine M.b7 _ _ ?_ (M.b9 _)
  rcases M.b10 (M.fSE X Y) M.zero with h | h
  · exact h
  · by_cases heq : M.zero = M.fSE X Y
    · exact heq ▸ h
    · exact absurd ((M.fSE_minimal X Y M.zero ⟨h, heq⟩).mp hX) hY

/-- Cobham `limRec` strictly truncates step outputs to the `ℒ_A^2` bound `t(k, ρ)`: iterating the
step `H(k, Z, X) = X` with constant bound `t = 1` keeps bit `0` of `X` and clears every bit `≥ 1`
after one step. -/
example (M : VPVModel) (X : M.Str) :
    let G : LFPStrTerm [.str] := .svar .here
    let H : LFPStrTerm [.num, .str, .str] := .svar (.there (.there .here))
    let t : L2NumTerm [.num, .str] := .one
    let T : LFPStrTerm [.str] := .limRec G H t .one (TermEnv.consStr (.svar .here) .nil)
    let ρ : Env M.Num M.Str [.str] := ScopedEnv.cons X ScopedEnv.empty
    (M.bit (T.eval M.toLFPInterp ρ) M.zero ↔ M.bit X M.zero) ∧
      ¬ M.bit (T.eval M.toLFPInterp ρ) M.one := by
  have h1 : M.one = M.add M.zero M.one :=
    (M.open_ind (.eqNum (.add .zero (.var .here)) (.var .here)) ScopedEnv.empty (M.b3 M.zero)
      (fun k (ih : M.add M.zero k = k) =>
        (M.b4 M.zero k).trans (congrArg (M.add · M.one) ih)) M.one).symm
  have h01 : M.lt M.zero M.one :=
    h1.symm ▸ (M.b11 M.zero M.zero).mp ((M.b10 M.zero M.zero).elim id id)
  dsimp only [LFPStrTerm.eval, LFPNumTerm.eval, TermEnv.eval]
  rw [h1, M.limRec_succ, M.limRec_succ, M.limRec_zero]
  exact ⟨and_iff_right h01, fun ⟨hlt, _⟩ => hlt.2 h1.symm⟩

/-- On concrete binary strings `5 = (101)₂` and `7 = (111)₂` in `standardVPVModel`, `fSE 5 7 = 1`
(the least differing bit index) and `fSE 5 5 = 3 = |5|`, exercising direct `(ℕ, ℕ)` carrier,
`Nat.testBit`, and `Nat.size` visibility of `standardVPVModel` across a `module` import. -/
example :
    standardVPVModel.fSE (5 : ℕ) (7 : ℕ) = (1 : ℕ) ∧
      standardVPVModel.fSE (5 : ℕ) (5 : ℕ) = (3 : ℕ) := by
  let k : ℕ := standardVPVModel.fSE (5 : ℕ) (7 : ℕ)
  let m : ℕ := standardVPVModel.fSE (5 : ℕ) (5 : ℕ)
  have h57 : k = 1 := by
    have hle : k ≤ 3 := standardVPVModel.fSE_le (5 : ℕ) (7 : ℕ)
    have hne0 : k ≠ 0 := fun h0 =>
      standardVPVModel.fSE_diff (5 : ℕ) (7 : ℕ) ⟨hle, by change k ≠ 3; omega⟩
        (show (5 : ℕ).testBit k = true ↔ (7 : ℕ).testBit k = true by rw [h0]; decide)
    have hle1 : k ≤ 1 := Nat.not_lt.mp fun hgt =>
      (by decide : ¬ ((5 : ℕ).testBit 1 = true ↔ (7 : ℕ).testBit 1 = true))
        (standardVPVModel.fSE_minimal (5 : ℕ) (7 : ℕ) (1 : ℕ) ⟨hgt.le, hgt.ne⟩)
    omega
  have h55 : m = 3 := by
    have hle : m ≤ 3 := standardVPVModel.fSE_le (5 : ℕ) (5 : ℕ)
    by_contra hne
    exact standardVPVModel.fSE_diff (5 : ℕ) (5 : ℕ) ⟨hle, hne⟩ Iff.rfl
  exact ⟨h57, h55⟩

/-- Concrete bounded existential formula `φ(x) := ∃ z < x, z + z = x` (evenness of positive `x`):
its quantifier-free `ℒ_FP` translation `φ.toOpen` holds at `4` and fails at `0` and `3` in
`standardVPVModel` across a `module` import. -/
example :
    let evenPos : Sigma0BFormula [.num] :=
      .bEx (.var .here) (.eqNum (.add (.var .here) (.var .here)) (.var (.there .here)))
    let evalAt (n : ℕ) : Prop :=
      evenPos.toOpen.Realize standardVPVModel.toLFPInterp (ScopedEnv.cons n ScopedEnv.empty)
    evalAt 4 ∧ ¬ evalAt 0 ∧ ¬ evalAt 3 := by
  intro evenPos evalAt
  have heval : ∀ n : ℕ, evalAt n ↔ ∃ z : ℕ, (z ≤ n ∧ z ≠ n) ∧ z + z = n := fun n =>
    standardVPVModel.realize_toOpen evenPos (ScopedEnv.cons n ScopedEnv.empty)
  rw [heval, heval, heval]
  exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩,
    fun ⟨z, ⟨hz, hne⟩, _⟩ => by omega,
    fun ⟨z, _, heq⟩ => by omega⟩

/-- `LFPNumTerm.bound`, `LFPStrTerm.lenBound`, and `Sigma0BFormula.toOpen` reduce definitionally
across an ordinary `module` import, both on base constructors and on `minNum`, `limRec`, `bAll`,
and `bEx` terms and formulas. -/
example :
    (LFPNumTerm.zero (Γ := [])).bound = .zero ∧
    (LFPNumTerm.minNum (.add (.var .here) .one) (.leNum (.var .here) .zero)
        (.consNum (.pd (.var .here)) .nil) : LFPNumTerm [.num]).bound =
      .add (.var .here) .one ∧
    (LFPStrTerm.limRec (.svar .here) (.svar (.there (.there .here)))
        (.add (.var .here) (.len (.there .here))) .one
        (.consStr (.svar .here) .nil) : LFPStrTerm [.str]).lenBound =
      .add (.len .here) (.add .one (.len .here)) :=
  ⟨rfl, rfl, rfl⟩

example {Γ : List Sort2} (u : LFPNumTerm Γ) (φ : Sigma0BFormula (.num :: Γ)) :
    (Sigma0BFormula.bAll u φ).toOpen =
      .eqNum (.minNum u.bound
        (.and (.not (.leNum (u.ren fun v => .there v) (.var .here))) (.not φ.toOpen))
        (TermEnv.id Γ)) u.bound.toLFP ∧
    (Sigma0BFormula.bEx (.var .here)
        (.eqNum (.add (.var .here) (.var .here)) (.var (.there .here))) :
        Sigma0BFormula [.num]).toOpen =
      .not (.eqNum (.minNum (.var .here)
        (.and (.not (.leNum (.var (.there .here)) (.var .here)))
          (.eqNum (.add (.var .here) (.var .here)) (.var (.there .here))))
        (.consNum (.var .here) .nil)) (.var .here)) :=
  ⟨rfl, rfl⟩

end CslibFrontierTests.Logics.BoundedArithmetic.VPV
