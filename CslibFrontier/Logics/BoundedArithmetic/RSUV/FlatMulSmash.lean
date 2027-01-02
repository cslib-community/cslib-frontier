/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.RSUV.FlatArith
public import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.Basic
import Mathlib.Tactic.FinCases

/-!
# RSUV Flat String Multiplication, Smash, and `N^b ⊨ BASIC`

This module provides intermediate infrastructure for the **flat-model direction** (`N ↦ N^b`) of
the RSUV isomorphism ([CookNguyen2010], §8H.2 Definition 8.110 and Theorem 8.112): it defines
`Σ₁ᴮ` binary string multiplication (`strMul`) and smash (`strSmash N X Y := 2^{|X| · |Y|}`) inside
any `V^{r+1}` model `N`, proves the semiring and order laws (distributivity, commutativity,
associativity, monotonicity, `numToStr_mul`), constructs the flat single-sorted `L_{S_2}`
structure `toSingleSorted N` (`N^b`), and verifies all 32 axioms of Buss's `BASIC` theory in
`N^b` (`toSingleSorted_models_basicTheory`).

Remaining gap for the full bidirectional Theorem 8.112 RSUV isomorphism (left open for follow-up
modules): the sharp syntactic translation `ψ ↦ ψ^#` (§8H.3), `N^b ⊨ S^i_2 / T^i_2` (§8H.2
Theorem 8.112), and the round-trip model isomorphisms `(M^#)^b ≅ M` and `(N^b)^# ≅ N` (§8H.5
Corollary 8.121).

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

- `Cslib.Logic.BoundedArithmetic.RSUV.isStrMulAtF`, `isStrMulF`, `IsStrMulAt`, `IsStrMul`,
  `strMulAt`, `strMul`: `Σ₁ᴮ`-definable partial-product and full binary string multiplication
  on `N.Str` built via `exists_zeroInit_bitTable`.
- `Cslib.Logic.BoundedArithmetic.RSUV.strSmash`: binary string smash `2^{|X| · |Y|}`.
- `Cslib.Logic.BoundedArithmetic.RSUV.toSingleSorted`: flat single-sorted `L_{S_2}` structure
  `N^b` on `N.Str`.

## Main results

- `Cslib.Logic.BoundedArithmetic.RSUV.strMul_add_right`, `strMul_add_left`, `strMul_comm`,
  `strMul_assoc`, `strMul_strLe_iff_of_one_le`, `numToStr_mul`, `pow2Str_add`: full semiring
  and order laws for `strMul` and `pow2Str` in `V^{r+1}`.
- `Cslib.Logic.BoundedArithmetic.RSUV.toSingleSorted_models_basicTheory`: `BASIC`-base step of the
  flat-model direction showing every flat structure `N^b` (`N : ViModel (r + 1)`) models Buss's
  `BASIC`.

## References

- G. Takeuti, *RSUV Isomorphisms*, in *Arithmetic, Proof Theory, and Computational Complexity*
  (1993), pp. 364-386 (`Takeuti1993`); [S. Cook and P. Nguyen, *Logical Foundations of Proof
  Complexity*][CookNguyen2010] (September 3, 2008 author draft), §8H.2 Definition 8.110 and
  Theorem 8.112 (flat-model `BASIC` base step only; §8H.3 sharp translation, `N^b ⊨ S^i_2 / T^i_2`,
  and §8H.5 Corollary 8.121 round-trips remain open).
- Direct repository dependencies and references (`cslib-frontier`,
  `https://github.com/cslib-community/cslib-frontier`, Apache-2.0):
  - Edward Lockhart: `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`
    (commit `aae92eda7e6abbb9c14209be41845f4b5377d89f`) and
    `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` / `Arith.lean` (co-authored with
    Samuel Schlesinger, commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`), reused via
    `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/StringArith.lean`.
  - Samuel Schlesinger: `CslibFrontier/Logics/BoundedArithmetic/SingleSorted/Basic.lean`
    (commit `28eaeab09266cec938eec82bc4e8809cbd82f53d`) and
    `CslibFrontier/Logics/BoundedArithmetic/RSUV/FlatArith.lean`.
-/

namespace Cslib.Logic.BoundedArithmetic.RSUV

open FirstOrder Language Cslib.Logic.FO
open Cslib.Logic.BoundedArithmetic
open Cslib.Logic.BoundedArithmetic.SingleSorted

universe u

public section

section FlatMulSmash

/-! ### 1. `Σ₀ᴮ` Helpers and Multiplication-Table Formulas -/

/-- Variable renaming embedding context `[.str, .str, .str]` into `Γ`. -/
@[expose] def renStr3 {Γ : List Sort2} (v1 v2 v3 : ScopedVar Γ .str) :
    ∀ {s : Sort2}, ScopedVar ([Sort2.str, .str, .str] : List Sort2) s → ScopedVar Γ s
  | .str, .here => v1
  | .str, .there .here => v2
  | .str, .there (.there .here) => v3

private def renStr3Num {Γ : List Sort2} (v1 v2 v3 : ScopedVar Γ .str) (vN : ScopedVar Γ .num) :
    ∀ {s : Sort2}, ScopedVar ([Sort2.str, .str, .str, .num] : List Sort2) s → ScopedVar Γ s
  | .str, .here => v1
  | .str, .there .here => v2
  | .str, .there (.there .here) => v3
  | .num, .there (.there (.there .here)) => vN

private def shiftBitF {Γ : List Sort2} (vX : ScopedVar Γ .str) (vk vj : L2NumTerm Γ) :
    BoundedFormula2 Γ :=
  .bExNum (.len vX)
    (.and (.eqNum (.add (.var .here) (vk.ren .there)) (vj.ren .there))
      (.bit (.there vX) (.var .here)))

private def shiftLeftEqF {Γ : List Sort2} (vS vX : ScopedVar Γ .str) (vk vBnd : L2NumTerm Γ) :
    BoundedFormula2 Γ :=
  .bAllNum vBnd
    (.iff (.bit (.there vS) (.var .here)) (shiftBitF (.there vX) (vk.ren .there) (.var .here)))

private def cutStrEqF {Γ : List Sort2} (vC vX : ScopedVar Γ .str) (vk : L2NumTerm Γ) :
    BoundedFormula2 Γ :=
  .bAllNum vk (.iff (.bit (.there vC) (.var .here)) (.bit (.there vX) (.var .here)))

private def rowMulCarryF {Γ : List Sort2} (vT vX : ScopedVar Γ .str)
    (vW vk vj : L2NumTerm Γ) : BoundedFormula2 Γ :=
  let vU : L2NumTerm (.num :: Γ) := .var .here
  let vT1 := ScopedVar.there vT
  let vX1 := ScopedVar.there vX
  let vW1 := vW.ren .there
  let vk1 := vk.ren .there
  let vj1 := vj.ren .there
  .bExNum vj
    (.and (.bit vT1 (.add (.mul vk1 vW1) vU))
      (.and (shiftBitF vX1 vk1 vU)
        (.bAllNum vj1
          (.imp (.ltNum (vU.ren .there) (.var .here))
            (.or (.bit (.there vT1)
                (.add (.mul (vk1.ren .there) (vW1.ren .there)) (.var .here)))
              (shiftBitF (.there vX1) (vk1.ren .there) (.var .here)))))))

private def mulStepBitF {Γ : List Sort2} (vT vX vY : ScopedVar Γ .str)
    (vW vk vj : L2NumTerm Γ) : BoundedFormula2 Γ :=
  let prevBit := BoundedFormula2.bit vT (.add (.mul vk vW) vj)
  let sumBit := BoundedFormula2.iff (.iff prevBit (.not (shiftBitF vX vk vj)))
    (.not (rowMulCarryF vT vX vW vk vj))
  .or (.and (.bit vY vk) sumBit) (.and (.not (.bit vY vk)) prevBit)

private def isMulTableF {Γ : List Sort2} (vT vX vY : ScopedVar Γ .str)
    (vW vn : L2NumTerm Γ) : BoundedFormula2 Γ :=
  let row0 : BoundedFormula2 Γ := .bAllNum vW (.not (.bit (.there vT) (.var .here)))
  let vK : L2NumTerm (.num :: Γ) := .var .here
  let vW1 := vW.ren .there
  let vJ : L2NumTerm (.num :: .num :: Γ) := .var .here
  let vK2 := vK.ren .there
  let vW2 := vW1.ren .there
  let stepRow : BoundedFormula2 Γ :=
    .bAllNum vn (.bAllNum vW1
      (.iff (.bit (.there (.there vT)) (.add (.mul (.add vK2 .one) vW2) vJ))
        (mulStepBitF (.there (.there vT)) (.there (.there vX)) (.there (.there vY)) vW2 vK2 vJ)))
  .and (.leNum (.len vT) (.mul (.add vn .one) vW)) (.and row0 stepRow)

/-- `Σ₁ᴮ` formula expressing `IsStrMulAt` in context `[.str, .str, .str, .num]` (`Z, X, Y, n`). -/
def isStrMulAtF : BoundedFormula2 [.str, .str, .str, .num] :=
  let vZ : ScopedVar ([Sort2.str, .str, .str, .num] : List Sort2) .str := .here
  let vX : ScopedVar ([Sort2.str, .str, .str, .num] : List Sort2) .str := .there .here
  let vY : ScopedVar ([Sort2.str, .str, .str, .num] : List Sort2) .str := .there (.there .here)
  let vn : L2NumTerm [.str, .str, .str, .num] := .var (.there (.there (.there .here)))
  let W : L2NumTerm [.str, .str, .str, .num] := .add (.len vX) vn
  .and (.leNum (.len vZ) W)
    (.bExStr (.mul (.add vn .one) W)
      (.and (isMulTableF .here (.there vX) (.there vY) (W.ren .there) (vn.ren .there))
        (.bAllNum (W.ren .there)
          (.iff (.bit (.there (.there vZ)) (.var .here))
            (.bit (.there .here)
              (.add (.mul (vn.ren (.there ∘ .there)) (W.ren (.there ∘ .there))) (.var .here)))))))

/-- `isStrMulAtF` is `Σ₁ᴮ`. -/
theorem isStrMulAtF_isSigmaB {i : ℕ} : isStrMulAtF.IsSigmaB (i + 1) := by
  unfold isStrMulAtF
  exact ⟨by trivial, (BoundedFormula2.hasRank_bExStr_succ _).mpr
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (i + 1))⟩

/-- `Σ₁ᴮ` formula expressing `IsStrMul` in context `[.str, .str, .str]` (`Z, X, Y`). -/
def isStrMulF : BoundedFormula2 [.str, .str, .str] :=
  let vZ : ScopedVar ([Sort2.str, .str, .str] : List Sort2) .str := .here
  let vX : ScopedVar ([Sort2.str, .str, .str] : List Sort2) .str := .there .here
  let vY : ScopedVar ([Sort2.str, .str, .str] : List Sort2) .str := .there (.there .here)
  let vn : L2NumTerm [.str, .str, .str] := .len vY
  let W : L2NumTerm [.str, .str, .str] := .add (.len vX) vn
  .and (.leNum (.len vZ) W)
    (.bExStr (.mul (.add vn .one) W)
      (.and (isMulTableF .here (.there vX) (.there vY) (W.ren .there) (vn.ren .there))
        (.bAllNum (W.ren .there)
          (.iff (.bit (.there (.there vZ)) (.var .here))
            (.bit (.there .here)
              (.add (.mul (vn.ren (.there ∘ .there)) (W.ren (.there ∘ .there))) (.var .here)))))))

/-- `isStrMulF` is `Σ₁ᴮ`. -/
theorem isStrMulF_isSigmaB {i : ℕ} : isStrMulF.IsSigmaB (i + 1) := by
  unfold isStrMulF
  exact ⟨by trivial, (BoundedFormula2.hasRank_bExStr_succ _).mpr
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (i + 1))⟩

variable {r : ℕ} (N : ViModel.{u} (r + 1))

private lemma realize_shiftBitF {Γ : List Sort2} (vX : ScopedVar Γ .str) (vk vj : L2NumTerm Γ)
    (ρ : Env N.Num N.Str Γ) :
    (shiftBitF vX vk vj).Realize N.toL2Interp ρ ↔
      N.bit (shiftLeft N (ρ vX) (vk.eval2 N.toL2Interp ρ)) (vj.eval2 N.toL2Interp ρ) := by
  let X : N.Str := ρ vX
  simp only [shiftBitF, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here,
    env_cons_num_there, L2NumTerm.eval2_ren_num1]
  change (∃ z : N.Num, N.lt z (N.len X) ∧
      N.add z (vk.eval2 N.toL2Interp ρ) = vj.eval2 N.toL2Interp ρ ∧ N.bit X z) ↔
    N.bit (shiftLeft N X (vk.eval2 N.toL2Interp ρ)) (vj.eval2 N.toL2Interp ρ)
  rw [shiftLeft_bit]
  exact ⟨fun ⟨t, _, ht, hX⟩ => ⟨t, ht, hX⟩, fun ⟨t, ht, hX⟩ => ⟨t, N.l1 _ t hX, ht, hX⟩⟩

private lemma realize_shiftLeftEqF {Γ : List Sort2} (vS vX : ScopedVar Γ .str)
    (vk vBnd : L2NumTerm Γ) (ρ : Env N.Num N.Str Γ)
    (hS : N.le (N.len (ρ vS)) (vBnd.eval2 N.toL2Interp ρ))
    (hXk : N.le (N.add (N.len (ρ vX)) (vk.eval2 N.toL2Interp ρ)) (vBnd.eval2 N.toL2Interp ρ)) :
    (shiftLeftEqF vS vX vk vBnd).Realize N.toL2Interp ρ ↔
      ρ vS = shiftLeft N (ρ vX) (vk.eval2 N.toL2Interp ρ) := by
  let S : N.Str := ρ vS
  let X : N.Str := ρ vX
  simp only [shiftLeftEqF, BoundedFormula2.Realize, BoundedFormula2.realize_iff, realize_shiftBitF,
    L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, L2NumTerm.eval2_ren_num1]
  change (∀ z : N.Num, N.lt z (vBnd.eval2 N.toL2Interp ρ) →
      (N.bit S z ↔ N.bit (shiftLeft N X (vk.eval2 N.toL2Interp ρ)) z)) ↔
    S = shiftLeft N X (vk.eval2 N.toL2Interp ρ)
  exact ⟨fun h => N.str_eq_of_len_le_of_bit_iff hS (N.le_trans (shiftLeft_len_le N _ _) hXk) h,
    fun h i _ => by rw [h]⟩

private lemma realize_cutStrEqF {Γ : List Sort2} (vC vX : ScopedVar Γ .str)
    (vk : L2NumTerm Γ) (ρ : Env N.Num N.Str Γ)
    (hC : N.le (N.len (ρ vC)) (vk.eval2 N.toL2Interp ρ)) :
    (cutStrEqF vC vX vk).Realize N.toL2Interp ρ ↔
      ρ vC = N.cutStr (ρ vX) (vk.eval2 N.toL2Interp ρ) := by
  let C : N.Str := ρ vC
  let X : N.Str := ρ vX
  simp only [cutStrEqF, BoundedFormula2.Realize, BoundedFormula2.realize_iff, L2NumTerm.eval2,
    env_cons_num_here, env_cons_num_there]
  change (∀ z : N.Num, N.lt z (vk.eval2 N.toL2Interp ρ) → (N.bit C z ↔ N.bit X z)) ↔
    C = N.cutStr X (vk.eval2 N.toL2Interp ρ)
  exact ⟨fun h => N.str_eq_of_len_le_of_bit_iff hC (N.cutStr_len_le X _) fun i hi =>
      (h i hi).trans ((N.cutStr_bit X _ i).trans (and_iff_right hi)).symm,
    fun h i hi => by
      rw [h, N.cutStr_bit]
      exact ⟨(·.2), fun hx => ⟨hi, hx⟩⟩⟩

private def rowMulCarry (T X : N.Str) (W k j : N.Num) : Prop :=
  ∃ u : N.Num, N.lt u j ∧ N.bit T (N.add (N.mul k W) u) ∧ N.bit (shiftLeft N X k) u ∧
    ∀ t : N.Num, N.lt t j → N.lt u t →
      N.bit T (N.add (N.mul k W) t) ∨ N.bit (shiftLeft N X k) t

private lemma realize_rowMulCarryF {Γ : List Sort2} (vT vX : ScopedVar Γ .str)
    (vW vk vj : L2NumTerm Γ) (ρ : Env N.Num N.Str Γ) :
    (rowMulCarryF vT vX vW vk vj).Realize N.toL2Interp ρ ↔
      rowMulCarry N (ρ vT) (ρ vX) (vW.eval2 N.toL2Interp ρ)
        (vk.eval2 N.toL2Interp ρ) (vj.eval2 N.toL2Interp ρ) := by
  simp only [rowMulCarryF, rowMulCarry, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    realize_shiftBitF, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
    L2NumTerm.eval2_ren_num1]

private def mulStepBit (X Y : N.Str) (T : N.Str) (W k j : N.Num) : Prop :=
  (N.bit Y k ∧
    ((N.bit T (N.add (N.mul k W) j) ↔ ¬ N.bit (shiftLeft N X k) j) ↔
      ¬ rowMulCarry N T X W k j)) ∨
  (¬ N.bit Y k ∧ N.bit T (N.add (N.mul k W) j))

private lemma realize_mulStepBitF {Γ : List Sort2} (vT vX vY : ScopedVar Γ .str)
    (vW vk vj : L2NumTerm Γ) (ρ : Env N.Num N.Str Γ) :
    (mulStepBitF vT vX vY vW vk vj).Realize N.toL2Interp ρ ↔
      mulStepBit N (ρ vX) (ρ vY) (ρ vT) (vW.eval2 N.toL2Interp ρ)
        (vk.eval2 N.toL2Interp ρ) (vj.eval2 N.toL2Interp ρ) := by
  simp only [mulStepBitF, mulStepBit, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
    realize_shiftBitF, realize_rowMulCarryF, L2NumTerm.eval2]

private abbrev isMulTableAt (T X Y : N.Str) (W n : N.Num) : Prop :=
  IsZeroInitBitTable N (mulStepBit N X Y) T W n

private lemma realize_isMulTableF {Γ : List Sort2} (vT vX vY : ScopedVar Γ .str)
    (vW vn : L2NumTerm Γ) (ρ : Env N.Num N.Str Γ) :
    (isMulTableF vT vX vY vW vn).Realize N.toL2Interp ρ ↔
      isMulTableAt N (ρ vT) (ρ vX) (ρ vY) (vW.eval2 N.toL2Interp ρ)
        (vn.eval2 N.toL2Interp ρ) := by
  simp only [isMulTableF, isMulTableAt, IsZeroInitBitTable, BoundedFormula2.Realize,
    BoundedFormula2.realize_iff, realize_mulStepBitF, L2NumTerm.eval2, env_cons_num_here,
    env_cons_num_there, L2NumTerm.eval2_ren_num1]

private lemma mulTable_row_bound {T X Y : N.Str} {W n : N.Num}
    (hT : isMulTableAt N T X Y W n) (hW : N.le (N.add (N.len X) n) W) :
    ∀ k : N.Num, N.le k n → ∀ j : N.Num, N.lt j W →
      N.bit T (N.add (N.mul k W) j) → N.lt j (N.add (N.len X) k) := by
  let vK : L2NumTerm [.num, .num, .num, .num, .str, .str] := .var (.there .here)
  let vW : L2NumTerm [.num, .num, .num, .num, .str, .str] :=
    .var (.there (.there (.there .here)))
  let φ : BoundedFormula2 [.num, .num, .num, .str, .str] :=
    .imp (.leNum (.var .here) (.var (.there .here)))
      (.bAllNum (.var (.there (.there .here)))
        (.imp (.bit (.there (.there (.there (.there .here)))) (.add (.mul vK vW) (.var .here)))
          (.ltNum (.var .here)
            (.add (.len (.there (.there (.there (.there (.there .here)))))) vK))))
  let ρ : Env N.Num N.Str [.num, .num, .str, .str] :=
    ScopedEnv.cons n (ScopedEnv.cons W (ScopedEnv.cons T (ScopedEnv.cons X ScopedEnv.empty)))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      (N.le k n → ∀ j : N.Num, N.lt j W →
        N.bit T (N.add (N.mul k W) j) → N.lt j (N.add (N.len X) k)) := by
    simp only [φ, vK, vW, ρ, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there]
  intro k
  refine (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB (r + 1)) ρ
    ((hreal N.zero).mpr fun _ j hj hbit => absurd (by simpa [N.zero_mul, N.zero_add] using hbit)
      (hT.2.1 j hj))
    (fun m ih => (hreal (N.add m N.one)).mpr fun hm1 j hj hbit => by
      have hm : N.lt m n := N.succ_le_iff_lt.mp hm1
      have hih := (hreal m).mp ih hm.1
      rw [hT.2.2 m hm j hj] at hbit
      rcases hbit with ⟨_, hsum⟩ | ⟨_, hprev⟩
      · refine Classical.byContradiction fun hnj => ?_
        have hge : N.le (N.add (N.len X) (N.add m N.one)) j := N.not_lt_iff_le.mp hnj
        have hlt_j : N.lt (N.add (N.len X) m) j :=
          N.lt_of_lt_of_le (N.b4 (N.len X) m ▸ N.lt_succ_self _) hge
        have hnT : ¬ N.bit T (N.add (N.mul m W) j) :=
          fun h => N.not_lt_of_le hlt_j.1 (hih j hj h)
        have hnS : ¬ N.bit (shiftLeft N X m) j := fun h =>
          N.not_lt_of_le hlt_j.1 (N.lt_of_lt_of_le (N.l1 _ j h) (shiftLeft_len_le N X m))
        have hnC : ¬ rowMulCarry N T X W m j := by
          rintro ⟨u, _, _, hSu, hprop⟩
          have hu : N.lt u (N.add (N.len X) m) :=
            N.lt_of_lt_of_le (N.l1 _ u hSu) (shiftLeft_len_le N X m)
          rcases hprop (N.add (N.len X) m) hlt_j hu with hTm | hSm
          · exact N.lt_irrefl _ (hih _
              (N.lt_of_lt_of_le (N.add_lt_add_left hm (N.len X)) hW) hTm)
          · exact N.lt_irrefl _ (N.lt_of_lt_of_le (N.l1 _ _ hSm) (shiftLeft_len_le N X m))
        simp [hnT, hnS, hnC] at hsum
      · exact N.lt_trans (hih j hj hprev) (N.b4 (N.len X) m ▸ N.lt_succ_self _)) k)

private lemma mulTable_unique {T₁ T₂ X Y : N.Str} {W₁ W₂ n₁ n₂ n : N.Num}
    (h1 : isMulTableAt N T₁ X Y W₁ n₁) (h2 : isMulTableAt N T₂ X Y W₂ n₂)
    (hn₁ : N.le n n₁) (hn₂ : N.le n n₂)
    (hW₁ : N.le (N.add (N.len X) n) W₁) (hW₂ : N.le (N.add (N.len X) n) W₂) :
    ∀ k : N.Num, N.le k n → ∀ j : N.Num, N.lt j (N.add (N.len X) n) →
      (N.bit T₁ (N.add (N.mul k W₁) j) ↔ N.bit T₂ (N.add (N.mul k W₂) j)) := by
  let vK : L2NumTerm [.num, .num, .num, .num, .num, .str, .str, .str] := .var (.there .here)
  let vW1 : L2NumTerm [.num, .num, .num, .num, .num, .str, .str, .str] :=
    .var (.there (.there (.there .here)))
  let vW2 : L2NumTerm [.num, .num, .num, .num, .num, .str, .str, .str] :=
    .var (.there (.there (.there (.there .here))))
  let vBnd : L2NumTerm [.num, .num, .num, .num, .str, .str, .str] :=
    .add (.len (.there (.there (.there (.there (.there (.there .here))))))) (.var (.there .here))
  let φ : BoundedFormula2 [.num, .num, .num, .num, .str, .str, .str] :=
    .imp (.leNum (.var .here) (.var (.there .here)))
      (.bAllNum vBnd
        (.iff (.bit (.there (.there (.there (.there (.there .here)))))
            (.add (.mul vK vW1) (.var .here)))
          (.bit (.there (.there (.there (.there (.there (.there .here))))))
            (.add (.mul vK vW2) (.var .here)))))
  let ρ : Env N.Num N.Str [.num, .num, .num, .str, .str, .str] :=
    ScopedEnv.cons n (ScopedEnv.cons W₁ (ScopedEnv.cons W₂
      (ScopedEnv.cons T₁ (ScopedEnv.cons T₂ (ScopedEnv.cons X ScopedEnv.empty)))))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      (N.le k n → ∀ j : N.Num, N.lt j (N.add (N.len X) n) →
        (N.bit T₁ (N.add (N.mul k W₁) j) ↔ N.bit T₂ (N.add (N.mul k W₂) j))) := by
    simp only [φ, vBnd, vK, vW1, vW2, ρ, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there]
  intro k
  refine (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB (r + 1)) ρ
    ((hreal N.zero).mpr fun _ j hj => by
      simp only [N.zero_mul, N.zero_add]
      exact iff_of_false (h1.2.1 j (N.lt_of_lt_of_le hj hW₁))
        (h2.2.1 j (N.lt_of_lt_of_le hj hW₂)))
    (fun m ih => (hreal (N.add m N.one)).mpr fun hm1 j hj => by
      have hm : N.lt m n := N.succ_le_iff_lt.mp hm1
      have hih := (hreal m).mp ih hm.1
      rw [h1.2.2 m (N.lt_of_lt_of_le hm hn₁) j (N.lt_of_lt_of_le hj hW₁),
        h2.2.2 m (N.lt_of_lt_of_le hm hn₂) j (N.lt_of_lt_of_le hj hW₂)]
      have hcarry : rowMulCarry N T₁ X W₁ m j ↔ rowMulCarry N T₂ X W₂ m j :=
        exists_congr fun u => and_congr_right fun huj =>
          and_congr (hih u (N.lt_trans huj hj)) (and_congr_right fun _ =>
            forall_congr' fun t => imp_congr_right fun htj => imp_congr_right fun _ =>
              or_congr_left (hih t (N.lt_trans htj hj)))
      unfold mulStepBit
      rw [hih j hj, hcarry]) k)

/-! ### 2. Partial Products `strMulAt`, Multiplication `strMul`, and Semiring Laws -/

/-- `Σ₁ᴮ` partial-product relation `IsStrMulAt N X Y n Z`: `Z = X · cutStr(Y, n)`. -/
def IsStrMulAt (X Y : N.Str) (n : N.Num) (Z : N.Str) : Prop :=
  N.le (N.len Z) (N.add (N.len X) n) ∧
  ∃ T : N.Str, isMulTableAt N T X Y (N.add (N.len X) n) n ∧
    ∀ j : N.Num, N.lt j (N.add (N.len X) n) →
      (N.bit Z j ↔ N.bit T (N.add (N.mul n (N.add (N.len X) n)) j))

/-- `Σ₁ᴮ` multiplication graph `IsStrMul N X Y Z`: `Z = X · Y`. -/
def IsStrMul (X Y Z : N.Str) : Prop := IsStrMulAt N X Y (N.len Y) Z

/-- Satisfaction of `isStrMulAtF` coincides with `IsStrMulAt N`. -/
@[simp]
theorem realize_isStrMulAtF (X Y : N.Str) (n : N.Num) (Z : N.Str) :
    isStrMulAtF.Realize N.toL2Interp
      (ScopedEnv.cons Z (ScopedEnv.cons X (ScopedEnv.cons Y (ScopedEnv.cons n ScopedEnv.empty)))) ↔
      IsStrMulAt N X Y n Z := by
  simp only [isStrMulAtF, IsStrMulAt, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
    realize_isMulTableF, L2NumTerm.eval2, L2NumTerm.eval2_ren, env_cons_num_here,
    env_cons_num_there, env_cons_str_here, env_cons_str_there]
  refine and_congr_right fun _ => exists_congr fun T => ?_
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h1, h2⟩⟩

private lemma realize_isStrMulAtF_ren {Γ : List Sort2} (vZ vX vY : ScopedVar Γ .str)
    (vn : ScopedVar Γ .num) (ρ : Env N.Num N.Str Γ) :
    (isStrMulAtF.ren (renStr3Num vZ vX vY vn)).Realize N.toL2Interp ρ ↔
      IsStrMulAt N (ρ vX) (ρ vY) (ρ vn) (ρ vZ) := by
  rw [BoundedFormula2.realize_ren,
    BoundedFormula2.envPull_eq _
      (ScopedEnv.cons (ρ vZ) (ScopedEnv.cons (ρ vX) (ScopedEnv.cons (ρ vY)
        (ScopedEnv.cons (ρ vn) ScopedEnv.empty))))
      (fun {s} v => match s, v with
        | .str, .here => rfl | .str, .there .here => rfl
        | .str, .there (.there .here) => rfl | .num, .there (.there (.there .here)) => rfl)]
  exact realize_isStrMulAtF N (ρ vX) (ρ vY) (ρ vn) (ρ vZ)

/-- Satisfaction of `isStrMulF` coincides with `IsStrMul N`. -/
@[simp]
theorem realize_isStrMulF (X Y Z : N.Str) :
    isStrMulF.Realize N.toL2Interp
      (ScopedEnv.cons Z (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty))) ↔
      IsStrMul N X Y Z := by
  simp only [isStrMulF, IsStrMul, IsStrMulAt, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
    realize_isMulTableF, L2NumTerm.eval2, L2NumTerm.eval2_ren, env_cons_num_here,
    env_cons_num_there, env_cons_str_here, env_cons_str_there]
  refine and_congr_right fun _ => exists_congr fun T => ?_
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h1, h2⟩⟩

/-- Realization of renamed `isStrMulF`. -/
theorem realize_isStrMulF_ren {Γ : List Sort2} (vZ vX vY : ScopedVar Γ .str)
    (ρ : Env N.Num N.Str Γ) :
    (isStrMulF.ren (renStr3 vZ vX vY)).Realize N.toL2Interp ρ ↔
      IsStrMul N (ρ vX) (ρ vY) (ρ vZ) := by
  rw [BoundedFormula2.realize_ren,
    BoundedFormula2.envPull_eq _
      (ScopedEnv.cons (ρ vZ) (ScopedEnv.cons (ρ vX) (ScopedEnv.cons (ρ vY) ScopedEnv.empty)))
      (fun {s} v => match s, v with
        | .str, .here => rfl | .str, .there .here => rfl | .str, .there (.there .here) => rfl)]
  exact realize_isStrMulF N (ρ vX) (ρ vY) (ρ vZ)

private def mulTableStepF : BoundedFormula2 [.num, .num, .num, .str, .str, .str] :=
  mulStepBitF (.there (.there (.there .here))) (.there (.there (.there (.there .here))))
    (.there (.there (.there (.there (.there .here)))))
    (.var (.there (.there .here))) (.var (.there .here)) (.var .here)

private lemma exists_isStrMulAt (X Y : N.Str) (n : N.Num) : ∃ Z : N.Str, IsStrMulAt N X Y n Z := by
  let W := N.add (N.len X) n
  obtain ⟨T, hT⟩ := exists_zeroInit_bitTable N mulTableStepF (by trivial)
    (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty)) (mulStepBit N X Y)
    (fun T W k j => by
      simpa only [mulTableStepF, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
        env_cons_str_here, env_cons_str_there] using
        realize_mulStepBitF N (.there (.there (.there .here)))
          (.there (.there (.there (.there .here))))
          (.there (.there (.there (.there (.there .here)))))
          (.var (.there (.there .here))) (.var (.there .here)) (.var .here)
          (ScopedEnv.cons j (ScopedEnv.cons k (ScopedEnv.cons W
            (ScopedEnv.cons T (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty)))))))
    (fun T T' W m k j hkm hj hlow => by
      have hc : rowMulCarry N T X W k j ↔ rowMulCarry N T' X W k j :=
        exists_congr fun u => and_congr_right fun huj =>
          and_congr (hlow k hkm u (N.lt_trans huj hj)).symm (and_congr_right fun _ =>
            forall_congr' fun t => imp_congr_right fun htj => imp_congr_right fun _ =>
              or_congr_left (hlow k hkm t (N.lt_trans htj hj)).symm)
      unfold mulStepBit
      rw [(hlow k hkm j hj).symm, hc])
    W n
  let φ : BoundedFormula2 [.num, .num, .num, .str] :=
    .bit (.there (.there (.there .here)))
      (.add (.mul (.var (.there .here)) (.var (.there (.there .here)))) (.var .here))
  obtain ⟨Z, hZlen, hZbit⟩ := N.comp0 φ (by trivial)
    (ScopedEnv.cons n (ScopedEnv.cons W (ScopedEnv.cons T ScopedEnv.empty))) W
  exact ⟨Z, hZlen, T, hT, fun j hj => by
    rw [hZbit j]
    simp only [φ, W, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here,
      env_cons_num_there, env_cons_str_here, hj, true_and]⟩

private lemma isStrMulAt_unique {X Y : N.Str} {n : N.Num} {Z₁ Z₂ : N.Str}
    (h1 : IsStrMulAt N X Y n Z₁) (h2 : IsStrMulAt N X Y n Z₂) : Z₁ = Z₂ := by
  obtain ⟨hZ₁, T₁, hT₁, hb₁⟩ := h1
  obtain ⟨hZ₂, T₂, hT₂, hb₂⟩ := h2
  refine N.str_eq_of_len_le_of_bit_iff hZ₁ hZ₂ fun j hj => ?_
  rw [hb₁ j hj, hb₂ j hj]
  exact mulTable_unique N hT₁ hT₂ (N.le_refl n) (N.le_refl n) (N.le_refl _) (N.le_refl _) n
    (N.le_refl n) j hj

/-- Partial binary product `strMulAt N X Y n = X · cutStr(Y, n)`. -/
noncomputable def strMulAt (X Y : N.Str) (n : N.Num) : N.Str :=
  (exists_isStrMulAt N X Y n).choose

private lemma isStrMulAt_strMulAt (X Y : N.Str) (n : N.Num) :
    IsStrMulAt N X Y n (strMulAt N X Y n) := (exists_isStrMulAt N X Y n).choose_spec

/-- `IsStrMulAt N X Y n Z ↔ Z = strMulAt N X Y n`. -/
@[simp, scoped grind =]
theorem isStrMulAt_iff (X Y : N.Str) (n : N.Num) (Z : N.Str) :
    IsStrMulAt N X Y n Z ↔ Z = strMulAt N X Y n :=
  ⟨fun h => isStrMulAt_unique N h (isStrMulAt_strMulAt N X Y n),
    fun h => h ▸ isStrMulAt_strMulAt N X Y n⟩

private lemma strMulAt_len_le (X Y : N.Str) (n : N.Num) :
    N.le (N.len (strMulAt N X Y n)) (N.add (N.len X) n) :=
  (isStrMulAt_strMulAt N X Y n).1

/-- Binary string multiplication `strMul N X Y` in any `V^i` model (`i ≥ 1`)
([CookNguyen2010], §8H.2 Definition 8.110). -/
noncomputable def strMul (X Y : N.Str) : N.Str := strMulAt N X Y (N.len Y)

/-- `IsStrMul N X Y Z ↔ Z = strMul N X Y`. -/
@[simp, scoped grind =]
theorem isStrMul_iff (X Y Z : N.Str) : IsStrMul N X Y Z ↔ Z = strMul N X Y :=
  isStrMulAt_iff N X Y (N.len Y) Z

/-- `|strMul N X Y| ≤ |X| + |Y|`. -/
theorem strMul_len_le (X Y : N.Str) : N.le (N.len (strMul N X Y)) (N.add (N.len X) (N.len Y)) :=
  strMulAt_len_le N X Y (N.len Y)

/-- `strMulAt N X Y 0 = N.emptyStr`. -/
@[simp, scoped grind =]
theorem strMulAt_zero (X Y : N.Str) : strMulAt N X Y N.zero = N.emptyStr := by
  obtain ⟨hZ, T, hT, hb⟩ := isStrMulAt_strMulAt N X Y N.zero
  refine N.str_eq_of_len_le_of_bit_iff hZ (by simp [N.emptyStr_len]) fun j hj => ?_
  rw [hb j hj, N.zero_mul, N.zero_add]
  exact iff_of_false (hT.2.1 j hj) (N.emptyStr_bit j)

open Classical in
/-- Step recurrence for `strMulAt`. -/
theorem strMulAt_succ (X Y : N.Str) (k : N.Num) :
    strMulAt N X Y (N.add k N.one) =
      if N.bit Y k then N.strAdd (strMulAt N X Y k) (shiftLeft N X k) else strMulAt N X Y k := by
  obtain ⟨hZ1, T1, hT1, hb1⟩ := isStrMulAt_strMulAt N X Y (N.add k N.one)
  obtain ⟨hZ0, T0, hT0, hb0⟩ := isStrMulAt_strMulAt N X Y k
  let W0 := N.add (N.len X) k
  let W1 := N.add (N.len X) (N.add k N.one)
  have hW01 : N.le W0 W1 := N.add_le_add (N.le_refl _) (N.b8 k N.one)
  have hrow0 (j : N.Num) (hj : N.lt j W1) :
      N.bit (strMulAt N X Y k) j ↔ N.bit T1 (N.add (N.mul k W1) j) := by
    by_cases hj0 : N.lt j W0
    · rw [hb0 j hj0]
      exact mulTable_unique N hT0 hT1 (N.le_refl k) (N.b8 k N.one) (N.le_refl W0) hW01 k
        (N.le_refl k) j hj0
    · exact iff_of_false (fun h => hj0 (N.lt_of_lt_of_le (N.l1 _ j h) hZ0)) fun h =>
        hj0 (mulTable_row_bound N hT1 (N.le_refl W1) k (N.b8 k N.one) j hj h)
  have hcarry (j : N.Num) (hj : N.lt j W1) :
      rowMulCarry N T1 X W1 k j ↔ N.strCarry (strMulAt N X Y k) (shiftLeft N X k) j :=
    exists_congr fun u => and_congr_right fun huj =>
      and_congr (hrow0 u (N.lt_trans huj hj)).symm (and_congr_right fun _ =>
        forall_congr' fun t => ⟨fun h hut htj => (or_congr_left (hrow0 t (N.lt_trans htj hj))).mpr
            (h htj hut), fun h htj hut => (or_congr_left (hrow0 t (N.lt_trans htj hj))).mp
            (h hut htj)⟩)
  have hadd_le : N.le (N.len (N.strAdd (strMulAt N X Y k) (shiftLeft N X k))) W1 := by
    change N.le _ (N.add (N.len X) (N.add k N.one))
    rw [N.b4]
    exact N.strAdd_len_le_of_le hZ0 (shiftLeft_len_le N X k)
  refine N.str_eq_of_len_le_of_bit_iff hZ1 (by
      split_ifs
      · exact hadd_le
      · exact N.le_trans hZ0 hW01) fun j hj => ?_
  rw [hb1 j hj, hT1.2.2 k (N.lt_succ_self k) j hj]
  unfold mulStepBit
  by_cases hYk : N.bit Y k
  · simp only [hYk, true_and, not_true_eq_false, false_and, or_false, ite_true, N.strAdd_bit]
    rw [← hrow0 j hj, hcarry j hj]
  · simp only [hYk, false_and, not_false_eq_true, true_and, false_or, ite_false]
    exact (hrow0 j hj).symm

/-- `strMul N X N.emptyStr = N.emptyStr`. -/
@[simp, scoped grind =]
theorem strMul_empty_right (X : N.Str) : strMul N X N.emptyStr = N.emptyStr := by
  unfold strMul
  rw [N.emptyStr_len, strMulAt_zero]

/-- `strMul N N.emptyStr Y = N.emptyStr`. -/
@[simp, scoped grind =]
theorem strMul_empty_left (Y : N.Str) : strMul N N.emptyStr Y = N.emptyStr := by
  refine ((isStrMul_iff N N.emptyStr Y N.emptyStr).mp ?_).symm
  refine ⟨by simp [N.emptyStr_len], N.emptyStr, ⟨by simp [N.emptyStr_len],
    fun j _ => N.emptyStr_bit j, fun k _ j _ => ?_⟩,
    fun j _ => iff_of_false (N.emptyStr_bit j) (N.emptyStr_bit _)⟩
  have hrc (W : N.Num) : ¬ rowMulCarry N N.emptyStr N.emptyStr W k j :=
    fun ⟨_, _, h, _⟩ => N.emptyStr_bit _ h
  unfold mulStepBit
  simp [N.emptyStr_bit, hrc]

/-- `strMul N X N.oneStr = X`. -/
@[simp, scoped grind =]
theorem strMul_one_right (X : N.Str) : strMul N X N.oneStr = X := by
  unfold strMul
  rw [N.oneStr_len, ← N.zero_add N.one, strMulAt_succ, strMulAt_zero]
  simp only [N.oneStr_bit, ite_true, N.empty_strAdd, shiftLeft_zero]

/-- `|Y| ≤ n → strMulAt N X Y n = strMul N X Y`. -/
theorem strMulAt_of_len_le (X Y : N.Str) {n : N.Num} (hn : N.le (N.len Y) n) :
    strMulAt N X Y n = strMul N X Y := by
  let φ : BoundedFormula2 [.num, .str, .str, .str] :=
    .imp (.leNum (.len (.there (.there .here))) (.var .here))
      (isStrMulAtF.ren (renStr3Num (.there (.there (.there .here))) (.there .here)
        (.there (.there .here)) .here))
  let ρ : Env N.Num N.Str [.str, .str, .str] :=
    ScopedEnv.cons X (ScopedEnv.cons Y (ScopedEnv.cons (strMul N X Y) ScopedEnv.empty))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      (N.le (N.len Y) k → strMulAt N X Y k = strMul N X Y) := by
    simp only [φ, ρ, BoundedFormula2.Realize, realize_isStrMulAtF_ren, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there, isStrMulAt_iff]
    exact imp_congr_right fun _ => eq_comm
  exact ((hreal n).mp (N.sigmaIB_ind φ ⟨by trivial, isStrMulAtF_isSigmaB.ren _⟩ ρ
    ((hreal N.zero).mpr fun h0 => by
      have hY0 : N.len Y = N.zero := N.eq_zero_of_le_zero h0
      unfold strMul
      rw [hY0])
    (fun k ih => (hreal (N.add k N.one)).mpr fun hk1 => by
      classical
      by_cases heq : N.len Y = N.add k N.one
      · unfold strMul
        rw [heq]
      · have hYk : N.le (N.len Y) k := (N.b11 (N.len Y) k).mpr ⟨hk1, heq⟩
        have hnb : ¬ N.bit Y k := fun h => N.not_lt_of_le hYk (N.l1 Y k h)
        rw [strMulAt_succ]
        simp only [hnb, ite_false]
        exact (hreal k).mp ih hYk) n)) hn

open Classical in
private lemma strMulAt_add_right_step {X Y Z : N.Str} {k : N.Num}
    (ih : N.strAdd (strMulAt N X Y k) (strMulAt N X Z k) =
      if N.strCarry Y Z k then N.strAdd (strMulAt N X (N.strAdd Y Z) k) (shiftLeft N X k)
      else strMulAt N X (N.strAdd Y Z) k) :
    N.strAdd (strMulAt N X Y (N.add k N.one)) (strMulAt N X Z (N.add k N.one)) =
      if N.strCarry Y Z (N.add k N.one) then
        N.strAdd (strMulAt N X (N.strAdd Y Z) (N.add k N.one)) (shiftLeft N X (N.add k N.one))
      else strMulAt N X (N.strAdd Y Z) (N.add k N.one) := by
  rw [strMulAt_succ, strMulAt_succ, strMulAt_succ]
  set A := strMulAt N X Y k
  set B := strMulAt N X Z k
  set C := strMulAt N X (N.strAdd Y Z) k
  set D := shiftLeft N X k
  have hDD : N.strAdd D D = shiftLeft N X (N.add k N.one) := by
    rw [strAdd_self, shiftLeft_shiftLeft, N.add_comm k N.one]
  simp only [N.strAdd_bit, N.strCarry_succ_iff]
  by_cases hY : N.bit Y k <;> by_cases hZ : N.bit Z k <;> by_cases hc : N.strCarry Y Z k <;>
    simp only [hY, hZ, hc, ite_true, ite_false, not_true_eq_false, not_false_eq_true, iff_true,
      iff_false, and_true, and_false, or_true, or_false] at ih ⊢
  · rw [N.strAdd_assoc A D, N.strAdd_comm D (N.strAdd B D), N.strAdd_assoc B D D,
      ← N.strAdd_assoc A B (N.strAdd D D), ih, hDD]
  · rw [N.strAdd_assoc A D, N.strAdd_comm D (N.strAdd B D), N.strAdd_assoc B D D,
      ← N.strAdd_assoc A B (N.strAdd D D), ih, hDD]
  · rw [N.strAdd_comm A D, N.strAdd_assoc, ih, N.strAdd_comm D, N.strAdd_assoc, hDD]
  · rw [N.strAdd_comm A D, N.strAdd_assoc, ih, N.strAdd_comm D C]
  · rw [← N.strAdd_assoc, ih, N.strAdd_assoc, hDD]
  · rw [← N.strAdd_assoc, ih]
  · exact ih
  · exact ih

private def mulAddRightF : BoundedFormula2 [.num, .str, .str, .str, .str] :=
  let vK : ScopedVar ([Sort2.str, .str, .str, .str, .str, .num, .str, .str, .str, .str] :
      List Sort2) .num := .there (.there (.there (.there (.there .here))))
  let vX : ScopedVar ([Sort2.str, .str, .str, .str, .str, .num, .str, .str, .str, .str] :
      List Sort2) .str := .there (.there (.there (.there (.there (.there .here)))))
  let vY : ScopedVar ([Sort2.str, .str, .str, .str, .str, .num, .str, .str, .str, .str] :
      List Sort2) .str := .there (.there (.there (.there (.there (.there (.there .here))))))
  let vZ : ScopedVar ([Sort2.str, .str, .str, .str, .str, .num, .str, .str, .str, .str] :
      List Sort2) .str :=
    .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
  let vW : ScopedVar ([Sort2.str, .str, .str, .str, .str, .num, .str, .str, .str, .str] :
      List Sort2) .str :=
    .there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))
  let bnd0 : L2NumTerm [.str, .str, .str, .str, .str, .num, .str, .str, .str, .str] :=
    .add (.len vX) (.var vK)
  let bnd5 : L2NumTerm [.str, .str, .str, .str, .str, .num, .str, .str, .str, .str] :=
    .add bnd0 .one
  .bExStr (.add (.len (.there .here)) (.var .here))
    (.bExStr (.add (.len (.there (.there .here))) (.var (.there .here)))
      (.bExStr (.add (.len (.there (.there (.there .here)))) (.var (.there (.there .here))))
        (.bExStr (.add (.add (.len (.there (.there (.there (.there .here)))))
            (.var (.there (.there (.there .here))))) .one)
          (.bExStr (.add (.len (.there (.there (.there (.there (.there .here))))))
              (.var (.there (.there (.there (.there .here))))))
            (.and (isStrMulAtF.ren (renStr3Num (.there (.there (.there (.there .here)))) vX vY vK))
              (.and (isStrMulAtF.ren (renStr3Num (.there (.there (.there .here))) vX vZ vK))
                (.and (isStrMulAtF.ren (renStr3Num (.there (.there .here)) vX vW vK))
                  (.and (strAddEqF (.there .here) (.there (.there (.there (.there .here))))
                      (.there (.there (.there .here))) bnd5)
                    (.and (shiftLeftEqF .here vX (.var vK) bnd0)
                      (.and (.imp (strCarryF (.var vK) vY vZ)
                          (strAddEqF (.there .here) (.there (.there .here)) .here bnd5))
                        (.imp (.not (strCarryF (.var vK) vY vZ))
                          (.eqStr (.there .here) (.there (.there .here))))))))))))))

/-- Right distributivity: `strMul N X (N.strAdd Y Z) = N.strAdd (strMul N X Y) (strMul N X Z)`. -/
theorem strMul_add_right (X Y Z : N.Str) :
    strMul N X (N.strAdd Y Z) = N.strAdd (strMul N X Y) (strMul N X Z) := by
  classical
  let W := N.strAdd Y Z
  let ρ : Env N.Num N.Str [.str, .str, .str, .str] :=
    ScopedEnv.cons X (ScopedEnv.cons Y (ScopedEnv.cons Z (ScopedEnv.cons W ScopedEnv.empty)))
  have hφ_rank : mulAddRightF.IsSigmaB (r + 1) := by
    simp only [mulAddRightF, BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨isStrMulAtF_isSigmaB.ren _, isStrMulAtF_isSigmaB.ren _, isStrMulAtF_isSigmaB.ren _,
      (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1),
      (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1),
      (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1),
      (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1)⟩
  have hreal (k : N.Num) : mulAddRightF.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      N.strAdd (strMulAt N X Y k) (strMulAt N X Z k) =
        if N.strCarry Y Z k then N.strAdd (strMulAt N X W k) (shiftLeft N X k)
        else strMulAt N X W k := by
    have hSlen := N.strAdd_len_le_of_le (strMulAt_len_le N X Y k) (strMulAt_len_le N X Z k)
    have hP3Sh := N.strAdd_len_le_of_le (strMulAt_len_le N X W k) (shiftLeft_len_le N X k)
    simp only [mulAddRightF, ρ, BoundedFormula2.Realize, realize_isStrMulAtF_ren,
      N.realize_strCarryF, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
      env_cons_str_here, env_cons_str_there, isStrMulAt_iff]
    constructor
    · rintro ⟨_, _, _, _, _, _, S, hS, Sh, hSh, rfl, rfl, rfl, hadd, hsh, hc1, hc2⟩
      obtain rfl : S = N.strAdd (strMulAt N X Y k) (strMulAt N X Z k) :=
        (N.realize_strAddEqF _ _ _ _ _ hS hSlen).mp hadd
      obtain rfl : Sh = shiftLeft N X k :=
        (realize_shiftLeftEqF N _ _ _ _ _ hSh (N.le_refl _)).mp hsh
      by_cases hc : N.strCarry Y Z k
      · simp only [hc, ite_true]
        exact (N.realize_strAddEqF _ _ _ _ _ hS hP3Sh).mp (hc1 hc)
      · simp only [hc, ite_false]
        exact hc2 hc
    · intro heq
      refine ⟨strMulAt N X Y k, strMulAt_len_le N X Y k, strMulAt N X Z k, strMulAt_len_le N X Z k,
        strMulAt N X W k, strMulAt_len_le N X W k,
        N.strAdd (strMulAt N X Y k) (strMulAt N X Z k), hSlen,
        shiftLeft N X k, shiftLeft_len_le N X k, rfl, rfl, rfl,
        (N.realize_strAddEqF _ _ _ _ _ hSlen hSlen).mpr rfl,
        (realize_shiftLeftEqF N _ _ _ _ _ (shiftLeft_len_le N X k) (N.le_refl _)).mpr rfl,
        fun hc => (N.realize_strAddEqF _ _ _ _ _ hSlen hP3Sh).mpr (by
          change N.strAdd (strMulAt N X Y k) (strMulAt N X Z k) =
            N.strAdd (strMulAt N X W k) (shiftLeft N X k)
          rw [heq, ite_eq_left_iff.mpr fun h => absurd hc h]),
        fun hnc => by
          change N.strAdd (strMulAt N X Y k) (strMulAt N X Z k) = strMulAt N X W k
          rw [heq, ite_eq_right_iff.mpr fun h => absurd h hnc]⟩
  let K := N.add (N.add (N.len Y) (N.len Z)) N.one
  have hK := (hreal K).mp (N.sigmaIB_ind mulAddRightF hφ_rank ρ
    ((hreal N.zero).mpr (by simp only [N.strCarry_zero, ite_false, strMulAt_zero, N.strAdd_empty]))
    (fun k ih => (hreal (N.add k N.one)).mpr (strMulAt_add_right_step N ((hreal k).mp ih))) K)
  have hncK := N.not_strCarry_of_len_le (N.b8 (N.len Y) (N.len Z))
    (N.le_add_left (N.len Y) (N.len Z)) (N.le_refl K)
  simp only [hncK, ite_false] at hK
  rw [strMulAt_of_len_le N X Y (N.le_trans (N.b8 _ _) (N.b8 _ _)),
    strMulAt_of_len_le N X Z (N.le_trans (N.le_add_left _ _) (N.b8 _ _)),
    strMulAt_of_len_le N X W (N.strAdd_len_le_of_le (N.b8 _ _) (N.le_add_left _ _))] at hK
  exact hK.symm

/-- `strMul N X (N.strSucc Y) = N.strAdd (strMul N X Y) X`. -/
theorem strMul_succ_right (X Y : N.Str) :
    strMul N X (N.strSucc Y) = N.strAdd (strMul N X Y) X := by
  rw [N.strSucc_eq_strAdd, strMul_add_right, strMul_one_right]

/-- `strMul N (shiftLeft N X m) Y = shiftLeft N (strMul N X Y) m`. -/
theorem strMul_shiftLeft_left (X Y : N.Str) (m : N.Num) :
    strMul N (shiftLeft N X m) Y = shiftLeft N (strMul N X Y) m := by
  let Xm := shiftLeft N X m
  let bnd : L2NumTerm [.str, .str, .num, .str, .str, .str, .num] :=
    .add (.add (.len (.there (.there (.there (.there .here)))))
      (.var (.there (.there .here))))
      (.var (.there (.there (.there (.there (.there (.there .here)))))))
  let φ : BoundedFormula2 [.num, .str, .str, .str, .num] :=
    .bExStr (.add (.len (.there (.there .here))) (.var .here))
      (.bExStr (.add (.add (.len (.there (.there (.there .here)))) (.var (.there .here)))
          (.var (.there (.there (.there (.there (.there .here)))))))
        (.and (isStrMulAtF.ren (renStr3Num (.there .here)
            (.there (.there (.there (.there .here))))
            (.there (.there (.there (.there (.there .here)))))
            (.there (.there .here))))
          (.and (isStrMulAtF.ren (renStr3Num .here
              (.there (.there (.there .here))) (.there (.there (.there (.there (.there .here)))))
              (.there (.there .here))))
            (shiftLeftEqF .here (.there .here)
              (.var (.there (.there (.there (.there (.there (.there .here))))))) bnd))))
  let ρ : Env N.Num N.Str [.str, .str, .str, .num] :=
    ScopedEnv.cons Xm (ScopedEnv.cons X (ScopedEnv.cons Y (ScopedEnv.cons m ScopedEnv.empty)))
  have hφ_rank : φ.IsSigmaB (r + 1) := by
    simp only [φ, BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨isStrMulAtF_isSigmaB.ren _, isStrMulAtF_isSigmaB.ren _,
      (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1)⟩
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      strMulAt N Xm Y k = shiftLeft N (strMulAt N X Y k) m := by
    simp only [φ, ρ, BoundedFormula2.Realize, realize_isStrMulAtF_ren, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there, isStrMulAt_iff]
    constructor
    · rintro ⟨P1, _, P2, hP2, rfl, rfl, hsh⟩
      exact (realize_shiftLeftEqF N _ _ _ _ _ hP2
        (N.add_le_add (strMulAt_len_le N X Y k) (N.le_refl m))).mp hsh
    · intro heq
      have hP2len : N.le (N.len (strMulAt N Xm Y k)) (N.add (N.add (N.len X) k) m) :=
        N.le_trans (strMulAt_len_le N Xm Y k) (by
          rw [N.add_assoc, N.add_comm k m, ← N.add_assoc]
          exact N.add_le_add (shiftLeft_len_le N X m) (N.le_refl k))
      exact ⟨strMulAt N X Y k, strMulAt_len_le N X Y k, strMulAt N Xm Y k, hP2len, rfl, rfl,
        (realize_shiftLeftEqF N _ _ _ _ _ hP2len
          (N.add_le_add (strMulAt_len_le N X Y k) (N.le_refl m))).mpr heq⟩
  exact (hreal (N.len Y)).mp (N.sigmaIB_ind φ hφ_rank ρ
    ((hreal N.zero).mpr (by rw [strMulAt_zero, strMulAt_zero, shiftLeft_empty]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [strMulAt_succ, strMulAt_succ, (hreal k).mp ih]
      by_cases hYk : N.bit Y k
      · simp only [hYk, ite_true]
        rw [shiftLeft_strAdd, shiftLeft_shiftLeft, shiftLeft_shiftLeft, N.add_comm m k]
      · simp only [hYk, ite_false])) (N.len Y))

private def mulAddLeftF : BoundedFormula2 [.num, .str, .str, .str, .str] :=
  let vK : ScopedVar ([Sort2.str, .str, .str, .num, .str, .str, .str, .str] : List Sort2) .num :=
    .there (.there (.there .here))
  let vS : ScopedVar ([Sort2.str, .str, .str, .num, .str, .str, .str, .str] : List Sort2) .str :=
    .there (.there (.there (.there .here)))
  let vX1 : ScopedVar ([Sort2.str, .str, .str, .num, .str, .str, .str, .str] : List Sort2) .str :=
    .there (.there (.there (.there (.there .here))))
  let vX2 : ScopedVar ([Sort2.str, .str, .str, .num, .str, .str, .str, .str] : List Sort2) .str :=
    .there (.there (.there (.there (.there (.there .here)))))
  let vY : ScopedVar ([Sort2.str, .str, .str, .num, .str, .str, .str, .str] : List Sort2) .str :=
    .there (.there (.there (.there (.there (.there (.there .here))))))
  let bnd : L2NumTerm [.str, .str, .str, .num, .str, .str, .str, .str] :=
    .add (.add (.add (.len vX1) (.len vX2)) (.var vK)) .one
  .bExStr (.add (.len (.there (.there .here))) (.var .here))
    (.bExStr (.add (.len (.there (.there (.there (.there .here))))) (.var (.there .here)))
      (.bExStr (.add (.add (.add (.len (.there (.there (.there (.there .here)))))
            (.len (.there (.there (.there (.there (.there .here)))))))
          (.var (.there (.there .here)))) .one)
        (.and (isStrMulAtF.ren (renStr3Num (.there (.there .here)) vX1 vY vK))
          (.and (isStrMulAtF.ren (renStr3Num (.there .here) vX2 vY vK))
            (.and (isStrMulAtF.ren (renStr3Num .here vS vY vK))
              (strAddEqF .here (.there (.there .here)) (.there .here) bnd))))))

/-- Left distributivity:
`strMul N (N.strAdd X₁ X₂) Y = N.strAdd (strMul N X₁ Y) (strMul N X₂ Y)`. -/
theorem strMul_add_left (X₁ X₂ Y : N.Str) :
    strMul N (N.strAdd X₁ X₂) Y = N.strAdd (strMul N X₁ Y) (strMul N X₂ Y) := by
  let S := N.strAdd X₁ X₂
  let ρ : Env N.Num N.Str [.str, .str, .str, .str] :=
    ScopedEnv.cons S (ScopedEnv.cons X₁ (ScopedEnv.cons X₂ (ScopedEnv.cons Y ScopedEnv.empty)))
  have hφ_rank : mulAddLeftF.IsSigmaB (r + 1) := by
    simp only [mulAddLeftF, BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨isStrMulAtF_isSigmaB.ren _, isStrMulAtF_isSigmaB.ren _, isStrMulAtF_isSigmaB.ren _,
      (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1)⟩
  have hreal (k : N.Num) : mulAddLeftF.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      strMulAt N S Y k = N.strAdd (strMulAt N X₁ Y k) (strMulAt N X₂ Y k) := by
    have hAB : N.le (N.len (N.strAdd (strMulAt N X₁ Y k) (strMulAt N X₂ Y k)))
        (N.add (N.add (N.add (N.len X₁) (N.len X₂)) k) N.one) :=
      N.strAdd_len_le_of_le
        (N.le_trans (strMulAt_len_le N X₁ Y k) (N.add_le_add (N.b8 _ _) (N.le_refl k)))
        (N.le_trans (strMulAt_len_le N X₂ Y k) (N.add_le_add (N.le_add_left _ _) (N.le_refl k)))
    have hSlen : N.le (N.len (strMulAt N S Y k))
        (N.add (N.add (N.add (N.len X₁) (N.len X₂)) k) N.one) :=
      N.le_trans (strMulAt_len_le N S Y k) (by
        rw [N.add_assoc, N.add_comm k N.one, ← N.add_assoc]
        exact N.add_le_add (N.strAdd_len_le_of_le (N.b8 _ _) (N.le_add_left _ _)) (N.le_refl k))
    simp only [mulAddLeftF, ρ, BoundedFormula2.Realize, realize_isStrMulAtF_ren, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there, isStrMulAt_iff]
    exact ⟨fun ⟨_, _, _, _, _, hP3, rfl, rfl, rfl, hadd⟩ =>
        (N.realize_strAddEqF _ _ _ _ _ hP3 hAB).mp hadd,
      fun heq => ⟨strMulAt N X₁ Y k, strMulAt_len_le N X₁ Y k,
        strMulAt N X₂ Y k, strMulAt_len_le N X₂ Y k, strMulAt N S Y k, hSlen, rfl, rfl, rfl,
        (N.realize_strAddEqF _ _ _ _ _ hSlen hAB).mpr heq⟩⟩
  exact (hreal (N.len Y)).mp (N.sigmaIB_ind mulAddLeftF hφ_rank ρ
    ((hreal N.zero).mpr (by rw [strMulAt_zero, strMulAt_zero, strMulAt_zero, N.strAdd_empty]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [strMulAt_succ, strMulAt_succ, strMulAt_succ, (hreal k).mp ih]
      by_cases hYk : N.bit Y k
      · simp only [hYk, ite_true, S, shiftLeft_strAdd]
        rw [N.strAdd_assoc (strMulAt N X₁ Y k), ← N.strAdd_assoc (strMulAt N X₂ Y k),
          N.strAdd_comm (strMulAt N X₂ Y k) (shiftLeft N X₁ k), N.strAdd_assoc (shiftLeft N X₁ k),
          ← N.strAdd_assoc (strMulAt N X₁ Y k)]
      · simp only [hYk, ite_false])) (N.len Y))

private lemma cutStr_succ_of_bit {Y : N.Str} {k : N.Num} (hYk : N.bit Y k) :
    N.cutStr Y (N.add k N.one) = N.strAdd (N.cutStr Y k) (pow2Str N k) := N.str_ext fun i => by
  have hnc : ¬ N.strCarry (N.cutStr Y k) (pow2Str N k) i := by
    rintro ⟨j, _, hCj, hPj, _⟩
    exact N.lt_irrefl k ((pow2Str_bit N k j).mp hPj ▸ ((N.cutStr_bit Y k j).mp hCj).1)
  rw [N.cutStr_bit, N.strAdd_bit, N.cutStr_bit, pow2Str_bit]
  by_cases hik : i = k
  · subst hik
    simp [hYk, N.lt_succ_self, hnc]
  · simp only [hik, hnc, not_false_eq_true, iff_true]
    exact ⟨fun ⟨hi, hYi⟩ => ⟨⟨N.le_of_lt_succ hi, hik⟩, hYi⟩,
      fun ⟨hi, hYi⟩ => ⟨N.lt_trans hi (N.lt_succ_self k), hYi⟩⟩

private lemma cutStr_succ_of_not_bit {Y : N.Str} {k : N.Num} (hYk : ¬ N.bit Y k) :
    N.cutStr Y (N.add k N.one) = N.cutStr Y k := N.str_ext fun i => by
  rw [N.cutStr_bit, N.cutStr_bit]
  refine ⟨fun ⟨hi, hYi⟩ => ⟨⟨N.le_of_lt_succ hi, fun e => hYk (e ▸ hYi)⟩, hYi⟩,
    fun ⟨hi, hYi⟩ => ⟨N.lt_trans hi (N.lt_succ_self k), hYi⟩⟩

/-- `strMul N N.oneStr Y = Y`. -/
@[simp, scoped grind =]
theorem strMul_one_left (Y : N.Str) : strMul N N.oneStr Y = Y := by
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .bExStr (.var .here)
      (.and (cutStrEqF .here (.there (.there (.there .here))) (.var (.there .here)))
        (isStrMulAtF.ren (renStr3Num .here (.there (.there .here))
          (.there (.there (.there .here))) (.there .here))))
  let ρ : Env N.Num N.Str [.str, .str] :=
    ScopedEnv.cons N.oneStr (ScopedEnv.cons Y ScopedEnv.empty)
  have hφ_rank : φ.IsSigmaB (r + 1) := (BoundedFormula2.hasRank_bExStr_succ _).mpr
    ⟨(by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1), isStrMulAtF_isSigmaB.ren _⟩
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      strMulAt N N.oneStr Y k = N.cutStr Y k := by
    simp only [φ, ρ, BoundedFormula2.Realize, realize_isStrMulAtF_ren, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there, isStrMulAt_iff]
    exact ⟨fun ⟨_, hC, hcut, rfl⟩ => (realize_cutStrEqF N _ _ _ _ hC).mp hcut,
      fun heq => ⟨N.cutStr Y k, N.cutStr_len_le Y k,
        (realize_cutStrEqF N _ _ _ _ (N.cutStr_len_le Y k)).mpr rfl, heq.symm⟩⟩
  have hfin := (hreal (N.len Y)).mp (N.sigmaIB_ind φ hφ_rank ρ
    ((hreal N.zero).mpr (by rw [strMulAt_zero, N.cutStr_zero]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [strMulAt_succ, (hreal k).mp ih]
      by_cases hYk : N.bit Y k
      · simp only [hYk, ite_true, ← pow2Str_eq_shiftLeft, cutStr_succ_of_bit N hYk]
      · simp only [hYk, ite_false, cutStr_succ_of_not_bit N hYk])) (N.len Y))
  rwa [N.cutStr_of_len_le (N.le_refl (N.len Y))] at hfin

/-- `strMul N (pow2Str N m) Y = shiftLeft N Y m`. -/
theorem strMul_pow2Str_left (m : N.Num) (Y : N.Str) :
    strMul N (pow2Str N m) Y = shiftLeft N Y m := by
  rw [pow2Str_eq_shiftLeft, strMul_shiftLeft_left, strMul_one_left]

/-- Commutativity of string multiplication: `strMul N X Y = strMul N Y X`. -/
theorem strMul_comm (X Y : N.Str) : strMul N X Y = strMul N Y X := by
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .bExStr (.var .here)
      (.bExStr (.add (.len (.there (.there .here))) (.var (.there .here)))
        (.and (cutStrEqF (.there .here) (.there (.there (.there (.there .here))))
            (.var (.there (.there .here))))
          (.and (isStrMulAtF.ren (renStr3Num .here (.there (.there (.there .here)))
              (.there (.there (.there (.there .here)))) (.there (.there .here))))
            (isStrMulF.ren (renStr3 .here (.there .here) (.there (.there (.there .here))))))))
  let ρ : Env N.Num N.Str [.str, .str] := ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty)
  have hφ_rank : φ.IsSigmaB (r + 1) := by
    simp only [φ, BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨(by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1),
      isStrMulAtF_isSigmaB.ren _, isStrMulF_isSigmaB.ren _⟩
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      strMulAt N X Y k = strMul N (N.cutStr Y k) X := by
    simp only [φ, ρ, BoundedFormula2.Realize, realize_isStrMulAtF_ren, realize_isStrMulF_ren,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here,
      env_cons_str_there, isStrMulAt_iff, isStrMul_iff]
    exact ⟨fun ⟨_, hC, _, _, hcut, rfl, hm2⟩ => (realize_cutStrEqF N _ _ _ _ hC).mp hcut ▸ hm2,
      fun heq => ⟨N.cutStr Y k, N.cutStr_len_le Y k, strMulAt N X Y k, strMulAt_len_le N X Y k,
        (realize_cutStrEqF N _ _ _ _ (N.cutStr_len_le Y k)).mpr rfl, rfl, heq⟩⟩
  have hfin := (hreal (N.len Y)).mp (N.sigmaIB_ind φ hφ_rank ρ
    ((hreal N.zero).mpr (by rw [strMulAt_zero, N.cutStr_zero, strMul_empty_left]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [strMulAt_succ, (hreal k).mp ih]
      by_cases hYk : N.bit Y k
      · simp only [hYk, ite_true, cutStr_succ_of_bit N hYk, strMul_add_left, strMul_pow2Str_left]
      · simp only [hYk, ite_false, cutStr_succ_of_not_bit N hYk])) (N.len Y))
  rwa [N.cutStr_of_len_le (N.le_refl (N.len Y))] at hfin

/-- `strMul N X (shiftLeft N Y m) = shiftLeft N (strMul N X Y) m`. -/
theorem strMul_shiftLeft_right (X Y : N.Str) (m : N.Num) :
    strMul N X (shiftLeft N Y m) = shiftLeft N (strMul N X Y) m := by
  rw [strMul_comm, strMul_shiftLeft_left, strMul_comm]

/-- `strMul N (N.strSucc N.oneStr) X = shiftLeft N X 1`. -/
theorem strMul_two (X : N.Str) : strMul N (N.strSucc N.oneStr) X = shiftLeft N X N.one := by
  rw [strMul_comm, strMul_succ_right, strMul_one_right, strAdd_self]

/-- Associativity of string multiplication:
`strMul N X (strMul N Y Z) = strMul N (strMul N X Y) Z`. -/
theorem strMul_assoc (X Y Z : N.Str) :
    strMul N X (strMul N Y Z) = strMul N (strMul N X Y) Z := by
  let XY := strMul N X Y
  let φ : BoundedFormula2 [.num, .str, .str, .str, .str] :=
    .bExStr (.add (.len (.there (.there .here))) (.var .here))
      (.bExStr (.add (.len (.there (.there (.there (.there (.there .here))))))
          (.var (.there .here)))
        (.and (isStrMulAtF.ren (renStr3Num (.there .here)
            (.there (.there (.there (.there .here))))
            (.there (.there (.there (.there (.there .here))))) (.there (.there .here))))
          (.and (isStrMulF.ren (renStr3 .here (.there (.there (.there .here))) (.there .here)))
            (isStrMulAtF.ren (renStr3Num .here
              (.there (.there (.there (.there (.there (.there .here))))))
              (.there (.there (.there (.there (.there .here))))) (.there (.there .here)))))))
  let ρ : Env N.Num N.Str [.str, .str, .str, .str] :=
    ScopedEnv.cons X (ScopedEnv.cons Y (ScopedEnv.cons Z (ScopedEnv.cons XY ScopedEnv.empty)))
  have hφ_rank : φ.IsSigmaB (r + 1) := by
    simp only [φ, BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨isStrMulAtF_isSigmaB.ren _, isStrMulF_isSigmaB.ren _, isStrMulAtF_isSigmaB.ren _⟩
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      strMul N X (strMulAt N Y Z k) = strMulAt N XY Z k := by
    simp only [φ, ρ, BoundedFormula2.Realize, realize_isStrMulAtF_ren, realize_isStrMulF_ren,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here,
      env_cons_str_there, isStrMulAt_iff, isStrMul_iff]
    exact ⟨fun ⟨_, _, _, _, rfl, hm2, rfl⟩ => hm2.symm, fun heq =>
      ⟨strMulAt N Y Z k, strMulAt_len_le N Y Z k, strMulAt N XY Z k, strMulAt_len_le N XY Z k,
        rfl, heq.symm, rfl⟩⟩
  exact (hreal (N.len Z)).mp (N.sigmaIB_ind φ hφ_rank ρ
    ((hreal N.zero).mpr (by rw [strMulAt_zero, strMulAt_zero, strMul_empty_right]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [strMulAt_succ, strMulAt_succ]
      by_cases hZk : N.bit Z k
      · simp only [hZk, ite_true]
        rw [strMul_add_right, (hreal k).mp ih, strMul_shiftLeft_right]
      · simp only [hZk, ite_false]
        exact (hreal k).mp ih)) (N.len Z))

private lemma strMul_ne_empty_of_ne_empty {A D : N.Str}
    (hA : A ≠ N.emptyStr) (hD : D ≠ N.emptyStr) : strMul N A D ≠ N.emptyStr := by
  obtain ⟨k, _, hk⟩ := N.b12 (fun h0 => hD (N.eq_emptyStr_iff.mpr h0))
  have hDk : N.bit D k := N.l2 D k hk
  have hDeq : D = N.strAdd (N.cutStr D k) (pow2Str N k) := by
    conv_lhs => rw [← N.cutStr_of_len_le (N.le_refl (N.len D)), ← hk]
    exact cutStr_succ_of_bit N hDk
  have hsh : shiftLeft N A k ≠ N.emptyStr := fun h0 => by
    have hlen := congrArg N.len h0
    rw [shiftLeft_len N hA k, N.emptyStr_len] at hlen
    exact hA (N.eq_emptyStr_iff.mpr (N.add_eq_zero_iff.mp hlen).1)
  have hlt : N.strLt (strMul N A (N.cutStr D k)) (strMul N A D) := by
    conv_rhs => rw [hDeq, strMul_add_right, strMul_comm N A (pow2Str N k), strMul_pow2Str_left]
    exact N.strLt_strAdd_of_ne_zero _ hsh
  exact fun h0 => N.strLe_iff_not_strLt.mp (N.emptyStr_strLe _) (h0 ▸ hlt)

/-- Positive multiplication preserves and reflects `strLe`: `1 ≤ A → (A · B ≤ A · C ↔ B ≤ C)`. -/
theorem strMul_strLe_iff_of_one_le {A : N.Str} (hA : N.strLe N.oneStr A) (B C : N.Str) :
    N.strLe (strMul N A B) (strMul N A C) ↔ N.strLe B C := by
  have h01 : N.strLt N.emptyStr N.oneStr := by
    simpa [N.strSucc_empty] using N.strLt_strSucc N.emptyStr
  have hAne : A ≠ N.emptyStr := fun h0 => N.strLe_iff_not_strLt.mp (h0 ▸ hA) h01
  have hfwd : ∀ X Y : N.Str, N.strLt X Y → N.strLt (strMul N A X) (strMul N A Y) := by
    intro X Y hXY
    have hDne : N.strSub Y X ≠ N.emptyStr := fun h0 =>
      N.strLt_irrefl X
        (((N.strSub_add_cancel (Or.inr hXY)).symm.trans (by rw [h0, N.empty_strAdd])) ▸ hXY)
    have hY : strMul N A Y = N.strAdd (strMul N A X) (strMul N A (N.strSub Y X)) :=
      calc strMul N A Y
        _ = strMul N A (N.strAdd (N.strSub Y X) X) := by rw [N.strSub_add_cancel (Or.inr hXY)]
        _ = N.strAdd (strMul N A X) (strMul N A (N.strSub Y X)) := by
          rw [N.strAdd_comm, strMul_add_right]
    rw [hY]
    exact N.strLt_strAdd_of_ne_zero _ (strMul_ne_empty_of_ne_empty N hAne hDne)
  exact ⟨fun h => (N.strLt_trichotomy B C).elim Or.inl fun h' => h'.elim Or.inr fun hCB =>
      absurd (hfwd C B hCB) (N.strLe_iff_not_strLt.mp h),
    fun h => h.elim (· ▸ Or.inl rfl) fun hBC => Or.inr (hfwd B C hBC)⟩

/-- `numToStr N (a · b) = strMul N (numToStr N a) (numToStr N b)`. -/
theorem numToStr_mul (a b : N.Num) :
    numToStr N (N.mul a b) = strMul N (numToStr N a) (numToStr N b) := by
  let A := numToStr N a
  let φ : BoundedFormula2 [.num, .num, .str] :=
    .bExStr (.var .here)
      (.bExStr (.mul (.var (.there (.there .here))) (.var (.there .here)))
        (.and (isNumToStrF.ren (renStrNum (.there .here) (.there (.there .here))))
          (.and (.bExNum (.add (.mul (.var (.there (.there (.there .here))))
                (.var (.there (.there .here)))) .one)
              (.and (.eqNum (.var .here) (.mul (.var (.there (.there (.there (.there .here)))))
                  (.var (.there (.there (.there .here))))))
                (isNumToStrF.ren (renStrNum (.there .here) .here))))
            (isStrMulF.ren (renStr3 .here (.there (.there (.there (.there .here))))
              (.there .here))))))
  let ρ : Env N.Num N.Str [.num, .str] := ScopedEnv.cons a (ScopedEnv.cons A ScopedEnv.empty)
  have hφ_rank : φ.IsSigmaB (r + 1) := by
    simp only [φ, BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨isNumToStrF_isSigmaB.ren _, ⟨by trivial, isNumToStrF_isSigmaB.ren _⟩,
      isStrMulF_isSigmaB.ren _⟩
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      numToStr N (N.mul a k) = strMul N A (numToStr N k) := by
    simp only [φ, ρ, BoundedFormula2.Realize, realize_isNumToStrF_ren, realize_isStrMulF_ren,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here,
      env_cons_str_there, isNumToStr_iff, isStrMul_iff]
    exact ⟨fun ⟨_, _, _, _, rfl, ⟨_, _, rfl, rfl⟩, hmul⟩ => hmul, fun heq =>
      ⟨numToStr N k, numToStr_len_le N k, numToStr N (N.mul a k), numToStr_len_le N _,
        rfl, ⟨N.mul a k, N.lt_succ_self _, rfl, rfl⟩, heq⟩⟩
  exact (hreal b).mp (N.sigmaIB_ind φ hφ_rank ρ
    ((hreal N.zero).mpr (by rw [N.b5, numToStr_zero, strMul_empty_right]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [N.b6, numToStr_add, (hreal k).mp ih, numToStr_succ, strMul_succ_right])) b)

/-- `pow2Str N (a + b) = strMul N (pow2Str N a) (pow2Str N b)`. -/
theorem pow2Str_add (a b : N.Num) :
    pow2Str N (N.add a b) = strMul N (pow2Str N a) (pow2Str N b) := by
  rw [strMul_pow2Str_left, pow2Str_eq_shiftLeft N b, shiftLeft_shiftLeft,
    pow2Str_eq_shiftLeft N (N.add a b), N.add_comm b a]

/-! ### 3. Flat Structure `N^b` (`toSingleSorted N`) and `N^b ⊨ BASIC` -/

end FlatMulSmash

/-- Binary string smash `strSmash N X Y := 2^{|X| · |Y|}`
([CookNguyen2010], §8H.2 Definition 8.110). -/
noncomputable def strSmash {r : ℕ} (N : ViModel.{u} r) (X Y : N.Str) : N.Str :=
  pow2Str N (N.mul (N.len X) (N.len Y))

/-- Defining equation of `strSmash`. -/
theorem strSmash_eq_pow2Str {r : ℕ} (N : ViModel.{u} r) (X Y : N.Str) :
    strSmash N X Y = pow2Str N (N.mul (N.len X) (N.len Y)) := by rfl

section FlatToSingleSorted

variable {r : ℕ} (N : ViModel.{u} (r + 1))

/-- Flat single-sorted `L_{S_2}` structure `N^b` on `N.Str` for any `V^i` model `N` (`i ≥ 1`)
([CookNguyen2010], §8H.2 Definition 8.110). -/
@[expose, instance_reducible]
noncomputable def toSingleSorted : ls2Lang.Structure N.Str where
  funMap
    | .zero, _ => N.emptyStr
    | .succ, v => N.strSucc (v 0)
    | .add, v => N.strAdd (v 0) (v 1)
    | .mul, v => strMul N (v 0) (v 1)
    | .half, v => strHalf N (v 0)
    | .len, v => numToStr N (N.len (v 0))
    | .smash, v => strSmash N (v 0) (v 1)
  RelMap
    | .le, v => N.strLe (v 0) (v 1)
    | .oracle e, _ => PEmpty.elim e

/-- Zero interpretation in `N^b`. -/
@[simp]
theorem toSingleSorted_zVal :
    @zVal (fun _ => PEmpty) N.Str (toSingleSorted N) = N.emptyStr := rfl

/-- Successor interpretation in `N^b`. -/
@[simp, scoped grind =]
theorem toSingleSorted_sVal (x : N.Str) :
    @sVal (fun _ => PEmpty) N.Str (toSingleSorted N) x = N.strSucc x := rfl

/-- Addition interpretation in `N^b`. -/
@[simp, scoped grind =]
theorem toSingleSorted_addVal (x y : N.Str) :
    @addVal (fun _ => PEmpty) N.Str (toSingleSorted N) x y = N.strAdd x y := rfl

/-- Multiplication interpretation in `N^b`. -/
@[simp, scoped grind =]
theorem toSingleSorted_mulVal (x y : N.Str) :
    @mulVal (fun _ => PEmpty) N.Str (toSingleSorted N) x y = strMul N x y := rfl

/-- Halving interpretation in `N^b`. -/
@[simp, scoped grind =]
theorem toSingleSorted_halfVal (x : N.Str) :
    @halfVal (fun _ => PEmpty) N.Str (toSingleSorted N) x = strHalf N x := rfl

/-- Length interpretation in `N^b`. -/
@[simp, scoped grind =]
theorem toSingleSorted_lenVal (x : N.Str) :
    @lenVal (fun _ => PEmpty) N.Str (toSingleSorted N) x = numToStr N (N.len x) := rfl

/-- Smash interpretation in `N^b`. -/
@[simp, scoped grind =]
theorem toSingleSorted_smashVal (x y : N.Str) :
    @smashVal (fun _ => PEmpty) N.Str (toSingleSorted N) x y = strSmash N x y := rfl

/-- Order interpretation in `N^b`. -/
@[simp, scoped grind =]
theorem toSingleSorted_leRel (x y : N.Str) :
    @leRel (fun _ => PEmpty) N.Str (toSingleSorted N) x y ↔ N.strLe x y := Iff.rfl

private lemma toSingleSorted_smash_double {X : N.Str} (hX : X ≠ N.emptyStr) :
    strSmash N N.oneStr (shiftLeft N X N.one) = shiftLeft N (strSmash N N.oneStr X) N.one ∧
    strSmash N N.oneStr (N.strSucc (shiftLeft N X N.one)) =
      shiftLeft N (strSmash N N.oneStr X) N.one := by
  have h1 : N.len N.oneStr = N.one := N.oneStr_len
  have hl1 : N.len (shiftLeft N X N.one) = N.add (N.len X) N.one := shiftLeft_len N hX N.one
  have hl2 : N.len (N.strSucc (shiftLeft N X N.one)) = N.add (N.len X) N.one :=
    len_strSucc_shiftLeft_one N X
  simp only [strSmash, h1, N.one_mul, hl1, hl2, pow2Str_eq_shiftLeft, shiftLeft_shiftLeft,
    and_self]

private lemma toSingleSorted_smash_add {X Y Z W : N.Str}
    (h : numToStr N (N.len X) = N.strAdd (numToStr N (N.len Y)) (numToStr N (N.len Z))) :
    strSmash N X W = strMul N (strSmash N Y W) (strSmash N Z W) := by
  rw [← numToStr_add] at h
  have heq := numToStr_inj N h
  simp only [strSmash, heq]
  rw [N.mul_comm (N.add _ _), N.left_distrib, N.mul_comm (N.len W), N.mul_comm (N.len W),
    pow2Str_add]

/-- Every flat structure `N^b` (`N : ViModel (r + 1)`) satisfies all 32 axioms of Buss's `BASIC`
(the `BASIC`-base step of the flat-model direction `N ↦ N^b` toward [CookNguyen2010], §8H.2
Definition 8.110 and Theorem 8.112; `N^b ⊨ S^i_2 / T^i_2`, the sharp translation, and the
round-trip isomorphisms remain open for follow-up modules). -/
theorem toSingleSorted_models_basicTheory :
    @FirstOrder.Language.Theory.Model ls2Lang N.Str (toSingleSorted N) basicTheory := by
  let _ : ls2Lang.Structure N.Str := toSingleSorted N
  rw [FirstOrder.Language.Theory.model_iff]
  rintro _ ⟨k, rfl⟩
  fin_cases k <;>
    simp only [basicAxiom, realize_closeAll, Formula.realize_imp,
      Formula.realize_not, Formula.realize_inf, Formula.realize_sup, Formula.realize_iff,
      Formula.realize_equal, realize_ls2Le, realize_ls2Zero, realize_ls2Succ, realize_ls2Add,
      realize_ls2Mul, realize_ls2Half, realize_ls2Len, realize_ls2Smash, Term.realize_var,
      toSingleSorted_zVal, toSingleSorted_sVal, toSingleSorted_addVal, toSingleSorted_mulVal,
      toSingleSorted_halfVal, toSingleSorted_lenVal, toSingleSorted_smashVal, toSingleSorted_leRel,
      N.strSucc_empty, strMul_two]
  · exact fun _ h => N.strLe_trans h (Or.inr (N.strLt_strSucc _))
  · exact fun _ h => N.strLt_irrefl _ (h ▸ N.strLt_strSucc _)
  · exact fun _ => N.emptyStr_strLe _
  · exact fun _ => ⟨fun ⟨h, hne⟩ => N.strLe_strSucc_iff.mpr (h.resolve_left hne),
      fun h => let hlt := N.strLe_strSucc_iff.mp h
        ⟨Or.inr hlt, fun e => N.strLt_irrefl _ (e ▸ hlt)⟩⟩
  · exact fun _ hv h0 => N.b1 _ (by
      simpa only [shiftLeft_len N hv N.one, N.emptyStr_len] using congrArg N.len h0)
  · exact fun _ => N.strLe_total _ _
  · exact fun _ h => N.strLe_antisymm h.1 h.2
  · exact fun _ h => N.strLe_trans h.1 h.2
  · simp [N.emptyStr_len]
  · exact fun _ hv => by
      rw [shiftLeft_len N hv N.one, len_strSucc_shiftLeft_one, numToStr_succ]
      exact ⟨rfl, rfl⟩
  · simp [N.oneStr_len]
  · exact fun _ h => (numToStr_strLe_iff N _ _).mpr (N.len_le_of_strLe h)
  · exact fun _ => by simp only [strSmash, pow2Str_len, numToStr_succ, numToStr_mul]
  · exact fun _ => by simp [strSmash, N.emptyStr_len]
  · exact fun _ hv => toSingleSorted_smash_double N hv
  · exact fun _ h => by simp only [strSmash, numToStr_inj N h]
  · exact fun _ h => toSingleSorted_smash_add N h
  · exact fun _ => by simp only [strSmash, N.mul_comm]
  · exact fun _ => strHalf_empty N
  · exact fun _ => strAdd_self N _ ▸ strHalf_eq_iff N _ _
  · exact fun _ h => strHalf_mono N h
  · exact fun _ => N.strAdd_empty _
  · exact fun _ => N.strAdd_strSucc _ _
  · exact fun _ => N.strAdd_comm _ _
  · exact fun _ => (N.strAdd_assoc _ _ _).symm
  · exact fun _ => (N.strAdd_strLe_strAdd_iff _ _ _).symm
  · exact fun _ => strMul_empty_right N _
  · exact fun _ => strMul_succ_right N _ _
  · exact fun _ => strMul_comm N _ _
  · exact fun _ => strMul_add_right N _ _ _
  · exact fun _ h => strMul_strLe_iff_of_one_le N h _ _
  · exact fun _ => strMul_assoc N _ _ _

end FlatToSingleSorted

end

end Cslib.Logic.BoundedArithmetic.RSUV
