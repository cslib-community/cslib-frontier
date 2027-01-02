/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.Basic
public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Models
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Sharp RSUV Model Map `M ↦ M^#` and `2-BASIC`

This module lays the model-theoretic foundation for the sharp direction of the RSUV isomorphism
(Takeuti 1993; [CookNguyen2010], §8H Definition 8.108 and Lemma 8.114):

* `L2Equiv`: isomorphisms of two-sorted `ℒ_A^2` interpretations, preserving `L2NumTerm.eval2`,
  `BoundedFormula2.Realize`, `strLt`, `strLe`, and `IsStrSucc`.
* `Log`, `pow2M`, `bitM`, `toTwoSortedL2`, `toTwoSortedTwoBasic`: the sharp interpretation `M^#`
  for any single-sorted model `M ⊨ S^1_2`, with `Num := Log(M) = { x ∈ M | ∃ y, x = |y| }`,
  `Str := M`, `len X := |X|`, and `bit X y := Bit(y, X) = 1`.
* Verification of all `2-BASIC` axioms (`toTwoSortedTwoBasic`) and coincidence of binary string
  order and string successor in `M^#` with `<`, `≤`, and `S` in `M`.

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.RSUV.L2Equiv`: isomorphism between two-sorted `ℒ_A^2`
  interpretations, with `L2Equiv.refl`, `L2Equiv.symm`, and `L2Equiv.mapEnv`.
* `Cslib.Logic.BoundedArithmetic.RSUV.Log`: logarithmic number sort `Log(M)`.
* `Cslib.Logic.BoundedArithmetic.RSUV.pow2M`, `bitM`: semantic power of two `2^x = 1 # w` and
  `y`-th bit predicate `Bit(y, X) = 1` in `M`.
* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2`, `toTwoSortedTwoBasic`: sharp two-sorted
  `ℒ_A^2` interpretation and `2-BASIC` model `M^#` for any `M ⊨ S^1_2`.

## Main results

* `Cslib.Logic.BoundedArithmetic.RSUV.L2Equiv.realize_iff`: `BoundedFormula2` satisfaction is
  invariant under `L2Equiv`.
* `Cslib.Logic.BoundedArithmetic.RSUV.s2Theory_mono`, `t2Theory_mono`: hierarchy monotonicity for
  `S^i_2` and `T^i_2`.
* `Cslib.Logic.BoundedArithmetic.RSUV.bitM_lt_len`, `bitM_of_succ_eq_len`, `ltRel_imp_strLt`:
  `2-BASIC` axioms `L1`, `L2`, and string-order correspondence via `Σ^b_1-LMAX`.
* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2_strLt_iff`, `toTwoSortedL2_strLe_iff`,
  `toTwoSortedL2_isStrSucc_iff`: string order and successor in `M^#` coincide with `M`.

## References

* G. Takeuti, *RSUV Isomorphisms*, in *Arithmetic, Proof Theory, and Computational Complexity*
  (1993), pp. 364-386 (`Takeuti1993`); [S. Cook and P. Nguyen, *Logical Foundations of Proof
  Complexity*][CookNguyen2010] (September 3, 2008 author draft), §8H Definition 8.108 and
  Lemma 8.114.
* Direct repository dependencies and references:
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` (co-authored with
    Samuel Schlesinger, commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`) and
    `CslibFrontier/Logics/BoundedArithmetic/VPV.lean` (commit
    `aae92eda7e6abbb9c14209be41845f4b5377d89f`): `L2Interp`, `L2NumTerm`, `BoundedFormula2`,
    `TwoBasicModel`, and `Env`.
  * Samuel Schlesinger, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/SingleSorted/Basic.lean`: `ls2Lang`,
    `basicTheory`, `s2Theory`, `t2Theory`, `LIND`, and `LMAX`.
-/

namespace Cslib.Logic.BoundedArithmetic.RSUV

open FirstOrder Language Cslib.Logic.FO
open Cslib.Logic.BoundedArithmetic
open Cslib.Logic.BoundedArithmetic.SingleSorted

universe u v

public section

/-! ### 1. Isomorphisms of Two-Sorted `ℒ_A^2` Interpretations -/

/-- An isomorphism between two-sorted `ℒ_A^2` interpretations `I` and `J`. -/
structure L2Equiv (I : L2Interp.{u}) (J : L2Interp.{v}) where
  /-- Bijection on the number sort. -/
  numEquiv : I.Num ≃ J.Num
  /-- Bijection on the string sort. -/
  strEquiv : I.Str ≃ J.Str
  /-- Preservation of `0`. -/
  map_zero : numEquiv I.zero = J.zero
  /-- Preservation of `1`. -/
  map_one : numEquiv I.one = J.one
  /-- Preservation of number addition. -/
  map_add : ∀ x y : I.Num, numEquiv (I.add x y) = J.add (numEquiv x) (numEquiv y)
  /-- Preservation of number multiplication. -/
  map_mul : ∀ x y : I.Num, numEquiv (I.mul x y) = J.mul (numEquiv x) (numEquiv y)
  /-- Preservation of number order `≤`. -/
  map_le : ∀ x y : I.Num, I.le x y ↔ J.le (numEquiv x) (numEquiv y)
  /-- Preservation of string length `|·|`. -/
  map_len : ∀ X : I.Str, numEquiv (I.len X) = J.len (strEquiv X)
  /-- Preservation of bit membership `X(y)`. -/
  map_bit : ∀ (X : I.Str) (y : I.Num), I.bit X y ↔ J.bit (strEquiv X) (numEquiv y)

namespace L2Equiv

/-- Reflexive `L2Equiv`. -/
@[expose] def refl (I : L2Interp.{u}) : L2Equiv I I :=
  ⟨Equiv.refl _, Equiv.refl _, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => Iff.rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- Inverse `L2Equiv`. -/
@[expose] def symm {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) : L2Equiv J I where
  numEquiv := e.numEquiv.symm
  strEquiv := e.strEquiv.symm
  map_zero := e.numEquiv.symm_apply_eq.mpr e.map_zero.symm
  map_one := e.numEquiv.symm_apply_eq.mpr e.map_one.symm
  map_add x y := e.numEquiv.symm_apply_eq.mpr (by rw [e.map_add, e.numEquiv.apply_symm_apply,
    e.numEquiv.apply_symm_apply])
  map_mul x y := e.numEquiv.symm_apply_eq.mpr (by rw [e.map_mul, e.numEquiv.apply_symm_apply,
    e.numEquiv.apply_symm_apply])
  map_le x y := by
    have h := e.map_le (e.numEquiv.symm x) (e.numEquiv.symm y)
    rw [e.numEquiv.apply_symm_apply, e.numEquiv.apply_symm_apply] at h
    exact h.symm
  map_len X := e.numEquiv.symm_apply_eq.mpr (by rw [e.map_len, e.strEquiv.apply_symm_apply])
  map_bit X y := by
    have h := e.map_bit (e.strEquiv.symm X) (e.numEquiv.symm y)
    rw [e.strEquiv.apply_symm_apply, e.numEquiv.apply_symm_apply] at h
    exact h.symm

/-- Map a two-sorted environment along an `L2Equiv`. -/
@[expose] def mapEnv {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) {Γ : List Sort2}
    (ρ : Env I.Num I.Str Γ) : Env J.Num J.Str Γ :=
  ⟨fun {s} v => match s with | .num => e.numEquiv (ρ v) | .str => e.strEquiv (ρ v)⟩

/-- Preservation of strict number order `<`. -/
theorem map_lt {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) (x y : I.Num) :
    I.lt x y ↔ J.lt (e.numEquiv x) (e.numEquiv y) :=
  and_congr (e.map_le x y) (not_congr e.numEquiv.injective.eq_iff.symm)

/-- Mapping a number-extended environment commutes with `ScopedEnv.cons`. -/
@[simp, scoped grind =]
theorem mapEnv_cons_num {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) {Γ : List Sort2}
    (x : I.Num) (ρ : Env I.Num I.Str Γ) :
    e.mapEnv (ScopedEnv.cons (D := SortCarrier I.Num I.Str) (i := .num) x ρ) =
      ScopedEnv.cons (D := SortCarrier J.Num J.Str) (i := .num) (e.numEquiv x) (e.mapEnv ρ) := by
  ext s v
  cases v with | here => rfl | there _ => cases s <;> rfl

/-- Mapping a string-extended environment commutes with `ScopedEnv.cons`. -/
@[simp, scoped grind =]
theorem mapEnv_cons_str {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) {Γ : List Sort2}
    (X : I.Str) (ρ : Env I.Num I.Str Γ) :
    e.mapEnv (ScopedEnv.cons (D := SortCarrier I.Num I.Str) (i := .str) X ρ) =
      ScopedEnv.cons (D := SortCarrier J.Num J.Str) (i := .str) (e.strEquiv X) (e.mapEnv ρ) := by
  ext s v
  cases v with | here => rfl | there _ => cases s <;> rfl

/-- `L2Equiv` commutes with `L2NumTerm.eval2`. -/
@[simp, scoped grind =]
theorem map_eval2 {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) {Γ : List Sort2}
    (t : L2NumTerm Γ) (ρ : Env I.Num I.Str Γ) :
    e.numEquiv (t.eval2 I ρ) = t.eval2 J (e.mapEnv ρ) := by
  induction t with
  | var _ => rfl
  | zero => exact e.map_zero
  | one => exact e.map_one
  | add _ _ iha ihb => simp only [L2NumTerm.eval2, e.map_add, iha, ihb]
  | mul _ _ iha ihb => simp only [L2NumTerm.eval2, e.map_mul, iha, ihb]
  | len _ => exact e.map_len _

/-- `BoundedFormula2` satisfaction is invariant under `L2Equiv`. -/
theorem realize_iff {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) {Γ : List Sort2}
    (φ : BoundedFormula2 Γ) (ρ : Env I.Num I.Str Γ) :
    φ.Realize I ρ ↔ φ.Realize J (e.mapEnv ρ) := by
  induction φ with
  | eqNum a b =>
    simp only [BoundedFormula2.Realize, ← e.map_eval2]
    exact e.numEquiv.injective.eq_iff.symm
  | eqStr _ _ => exact e.strEquiv.injective.eq_iff.symm
  | leNum _ _ => simp only [BoundedFormula2.Realize, ← e.map_eval2, ← e.map_le]
  | bit X a =>
    simp only [BoundedFormula2.Realize, ← e.map_eval2]
    exact e.map_bit (ρ X) (a.eval2 I ρ)
  | not _ ih => exact not_congr (ih ρ)
  | and _ _ ih1 ih2 => exact and_congr (ih1 ρ) (ih2 ρ)
  | or _ _ ih1 ih2 => exact or_congr (ih1 ρ) (ih2 ρ)
  | imp _ _ ih1 ih2 => exact imp_congr (ih1 ρ) (ih2 ρ)
  | bAllNum _ _ ih =>
    simp only [BoundedFormula2.Realize, ← e.map_eval2]
    refine e.numEquiv.forall_congr fun z => imp_congr (e.map_lt z _) ?_
    rw [← e.mapEnv_cons_num]
    exact ih _
  | bExNum _ _ ih =>
    simp only [BoundedFormula2.Realize, ← e.map_eval2]
    refine e.numEquiv.exists_congr fun z => and_congr (e.map_lt z _) ?_
    rw [← e.mapEnv_cons_num]
    exact ih _
  | bAllStr _ _ ih =>
    simp only [BoundedFormula2.Realize, ← e.map_eval2]
    refine e.strEquiv.forall_congr fun X => imp_congr (by rw [← e.map_len, ← e.map_le]) ?_
    rw [← e.mapEnv_cons_str]
    exact ih _
  | bExStr _ _ ih =>
    simp only [BoundedFormula2.Realize, ← e.map_eval2]
    refine e.strEquiv.exists_congr fun X => and_congr (by rw [← e.map_len, ← e.map_le]) ?_
    rw [← e.mapEnv_cons_str]
    exact ih _

/-- Preservation of strict binary string order `strLt`. -/
theorem map_strLt {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) (X Y : I.Str) :
    I.strLt X Y ↔ J.strLt (e.strEquiv X) (e.strEquiv Y) := by
  simp only [L2Interp.strLt]
  refine e.numEquiv.exists_congr fun m =>
    and_congr (not_congr (e.map_bit X m)) (and_congr (e.map_bit Y m) ?_)
  refine e.numEquiv.forall_congr fun j => imp_congr (e.map_lt m j) ?_
  exact iff_congr (e.map_bit X j) (e.map_bit Y j)

/-- Preservation of weak binary string order `strLe`. -/
theorem map_strLe {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) (X Y : I.Str) :
    I.strLe X Y ↔ J.strLe (e.strEquiv X) (e.strEquiv Y) :=
  or_congr e.strEquiv.apply_eq_iff_eq.symm (e.map_strLt X Y)

/-- Preservation of the binary string successor relation `IsStrSucc`. -/
theorem map_isStrSucc {I : L2Interp.{u}} {J : L2Interp.{v}} (e : L2Equiv I J) (X Y : I.Str) :
    I.IsStrSucc X Y ↔ J.IsStrSucc (e.strEquiv X) (e.strEquiv Y) := by
  simp only [L2Interp.IsStrSucc]
  exact and_congr (e.map_strLt X Y)
    (e.strEquiv.forall_congr fun Z => imp_congr (e.map_strLt X Z) (e.map_strLe Y Z))

end L2Equiv

/-! ### 2. `BASIC` Algebra Helpers and Sharp Model Map `M ↦ M^#` -/

section SharpModel

local notation:max "z₀" => zVal (R := fun _ => PEmpty)
local notation:max "Sₘ" => sVal (R := fun _ => PEmpty)
local notation:max "o₀" => sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))
local notation:max "t₀" =>
  sVal (R := fun _ => PEmpty) (sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty)))
local infixl:65 " +ₘ " => addVal (R := fun _ => PEmpty)
local infixl:70 " *ₘ " => mulVal (R := fun _ => PEmpty)
local notation:max "halfₘ" => halfVal (R := fun _ => PEmpty)
local notation:max "lenₘ" => lenVal (R := fun _ => PEmpty)
local infixl:75 " #ₘ " => smashVal (R := fun _ => PEmpty)
local infix:50 " ≤ₘ " => leRel (R := fun _ => PEmpty)
local infix:50 " <ₘ " => ltRel (R := fun _ => PEmpty)

/-- Monotonicity of `s2Theory`: every model of `S^j_2` models `S^i_2` for `i ≤ j`. -/
theorem s2Theory_mono {i j : ℕ} (hij : i ≤ j) {M : Type u} [ls2Lang.Structure M]
    [hM : M ⊨ s2Theory j] : M ⊨ s2Theory i :=
  Theory.Model.union (Theory.Model.mono hM Set.subset_union_left)
    ⟨fun _ ⟨k, φ, hφ, h⟩ => (Theory.model_iff _).mp hM _
      (Set.mem_union_right _ ⟨k, φ, hφ.mono hij, h⟩)⟩

/-- Monotonicity of `t2Theory`: every model of `T^j_2` models `T^i_2` for `i ≤ j`. -/
theorem t2Theory_mono {i j : ℕ} (hij : i ≤ j) {M : Type u} [ls2Lang.Structure M]
    [hM : M ⊨ t2Theory j] : M ⊨ t2Theory i :=
  Theory.Model.union (Theory.Model.mono hM Set.subset_union_left)
    ⟨fun _ ⟨k, φ, hφ, h⟩ => (Theory.model_iff _).mp hM _
      (Set.mem_union_right _ ⟨k, φ, hφ.mono hij, h⟩)⟩

private lemma bx0 {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory] {V : Type} [Finite V]
    {φ : ls2Lang.Formula V} (k : Fin 32) (hk : basicAxiom (fun _ => PEmpty) k = closeAll V φ)
    (v : V → M) : φ.Realize v :=
  (realize_closeAll V φ).mp (hk ▸ models_basicAxiom (R := fun _ => PEmpty) k) v

section BasicExtra
variable {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory]

/-- For `x ≠ 0`, `|2x| = S(|x|)` and `|S(2x)| = S(|x|)` in every model of `BASIC`. -/
theorem basic_len_double {x : M} (hx : x ≠ z₀) :
    lenₘ (t₀ *ₘ x) = Sₘ (lenₘ x) ∧ lenₘ (Sₘ (t₀ *ₘ x)) = Sₘ (lenₘ x) := by
  simpa [hx] using bx0 (M := M) 9 rfl ![x]

/-- Smash depends only on binary length in its first argument (`BASIC` axiom 15). -/
theorem basic_smash_congr_len {a b c : M} (h : lenₘ a = lenₘ b) : a #ₘ c = b #ₘ c := by
  simpa [h, Matrix.cons_val_two] using bx0 (M := M) 15 rfl ![a, b, c]

/-- Multiplicativity of smash in binary length (`BASIC` axiom 16). -/
theorem basic_smash_add_len {a b c d : M} (h : lenₘ a = lenₘ b +ₘ lenₘ c) :
    a #ₘ d = (b #ₘ d) *ₘ (c #ₘ d) := by
  simpa [h, Matrix.cons_val_two, Matrix.cons_val_three] using bx0 (M := M) 16 rfl ![a, b, c, d]

/-- Bidirectional right-addition monotonicity (`BASIC` axiom 25). -/
theorem basic_add_le_add_iff_right (a b c : M) : a ≤ₘ b ↔ a +ₘ c ≤ₘ b +ₘ c := by
  simpa [Matrix.cons_val_two] using bx0 (M := M) 25 rfl ![a, b, c]

/-- Left distributivity of multiplication over addition (`BASIC` axiom 29). -/
theorem basic_mul_add (a b c : M) : a *ₘ (b +ₘ c) = a *ₘ b +ₘ a *ₘ c := by
  simpa [Matrix.cons_val_two] using bx0 (M := M) 29 rfl ![a, b, c]

/-- Right cancellation for `+` in every model of `BASIC`. -/
theorem basic_add_right_cancel {a b c : M} (h : a +ₘ c = b +ₘ c) : a = b :=
  basic_le_antisymm ((basic_add_le_add_iff_right a b c).mpr (h ▸ basic_le_refl _))
    ((basic_add_le_add_iff_right b a c).mpr (h.symm ▸ basic_le_refl _))

/-- `S(a) + b = S(a + b)` in every model of `BASIC`. -/
theorem basic_succ_add (a b : M) : Sₘ a +ₘ b = Sₘ (a +ₘ b) := by
  rw [basic_add_comm, basic_add_succ, basic_add_comm]

/-- Injectivity of successor `S` in every model of `BASIC`. -/
theorem basic_succ_inj {a b : M} (h : Sₘ a = Sₘ b) : a = b :=
  basic_add_right_cancel (by rwa [basic_add_one, basic_add_one])

/-- `|S(2x)| = S(|x|)` for every `x` in every model of `BASIC`. -/
@[simp, scoped grind =]
theorem basic_len_succ_two_mul (x : M) : lenₘ (Sₘ (t₀ *ₘ x)) = Sₘ (lenₘ x) := by
  by_cases hx : x = z₀
  · rw [hx, basic_mul_zero, basic_len_one, basic_len_zero]
  · exact (basic_len_double hx).2

/-- `|x| < |y| → x ≤ y` in every model of `BASIC`. -/
theorem basic_le_of_len_lt {x y : M} (h : lenₘ x <ₘ lenₘ y) : x ≤ₘ y :=
  (basic_le_total (R := fun _ => PEmpty) x y).elim
    (fun hyx => absurd (basic_len_mono (R := fun _ => PEmpty) hyx)
      ((basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr h)) id

/-- Transitivity `a < b → b ≤ c → a < c` in every model of `BASIC`. -/
theorem basic_lt_of_lt_of_le {a b c : M} (h1 : a <ₘ b) (h2 : b ≤ₘ c) : a <ₘ c :=
  ⟨basic_le_trans h1.1 h2, fun e => h1.2 (basic_le_antisymm h1.1 (e ▸ h2))⟩

/-- Transitivity `a ≤ b → b < c → a < c` in every model of `BASIC`. -/
theorem basic_lt_of_le_of_lt {a b c : M} (h1 : a ≤ₘ b) (h2 : b <ₘ c) : a <ₘ c :=
  ⟨basic_le_trans h1 h2.1, fun e => h2.2 (basic_le_antisymm h2.1 (e ▸ h1))⟩

/-- `a < S(b) → a ≤ b` in every model of `BASIC`. -/
theorem basic_le_of_lt_succ {a b : M} (h : a <ₘ Sₘ b) : a ≤ₘ b :=
  (basic_le_total (R := fun _ => PEmpty) a b).elim (fun hba => by
    by_cases hab : b = a
    · exact hab ▸ basic_le_refl b
    · exact absurd ((basic_lt_iff_succ_le (R := fun _ => PEmpty) b a).mp ⟨hba, hab⟩)
        ((basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr h)) id

/-- `a < S(a)` in every model of `BASIC`. -/
theorem basic_lt_succ_self (a : M) : a <ₘ Sₘ a :=
  (basic_lt_iff_succ_le (R := fun _ => PEmpty) a (Sₘ a)).mpr (basic_le_refl _)

/-- `1 ≤ 1 # w` in every model of `BASIC`. -/
theorem basic_one_le_one_smash (w : M) : o₀ ≤ₘ o₀ #ₘ w :=
  (basic_one_le_iff_ne_zero _).mpr fun h0 =>
    basic_succ_ne_zero _ (by simpa only [basic_len_smash, basic_len_zero] using congrArg lenₘ h0)

/-- `|a| ≤ |b| → 1 # a ≤ 1 # b` in every model of `BASIC`. -/
theorem basic_one_smash_le_of_len_le {a b : M} (h : lenₘ a ≤ₘ lenₘ b) :
    o₀ #ₘ a ≤ₘ o₀ #ₘ b := by
  rw [basic_smash_comm o₀ a, basic_smash_comm o₀ b]
  by_cases heq : lenₘ a = lenₘ b
  · exact basic_smash_congr_len heq ▸ basic_le_refl _
  · exact basic_le_of_len_lt (by
      rw [basic_len_smash, basic_len_smash, basic_len_one, basic_mul_one, basic_mul_one]
      exact ⟨basic_add_one (R := fun _ => PEmpty) (lenₘ a) ▸
        basic_add_one (R := fun _ => PEmpty) (lenₘ b) ▸
        basic_add_le_add h (basic_le_refl o₀), fun e => heq (basic_succ_inj e)⟩)

/-- Left strict addition monotonicity `a < b → c + a < c + b` in every model of `BASIC`. -/
theorem basic_add_lt_add_left {a b c : M} (h : a <ₘ b) : c +ₘ a <ₘ c +ₘ b :=
  ⟨basic_add_le_add (basic_le_refl c) h.1, fun e => h.2 (basic_add_right_cancel
    (by rwa [basic_add_comm a c, basic_add_comm b c]))⟩

/-- Uniqueness of Euclidean division in every model of `BASIC`. -/
theorem basic_divMod_unique {p q₁ q₂ r₁ r₂ : M} (hr₁ : r₁ <ₘ p) (hr₂ : r₂ <ₘ p)
    (heq : q₁ *ₘ p +ₘ r₁ = q₂ *ₘ p +ₘ r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hle : ∀ a b ra rb : M, ra <ₘ p → rb <ₘ p → a *ₘ p +ₘ ra = b *ₘ p +ₘ rb → a ≤ₘ b :=
    fun a b ra rb _ hrb h => Classical.byContradiction fun hna => by
      have hba : Sₘ b ≤ₘ a := (basic_lt_iff_succ_le (R := fun _ => PEmpty) b a).mp
        ((basic_not_le_iff_lt (R := fun _ => PEmpty) a b).mp hna)
      have h2 : b *ₘ p +ₘ p ≤ₘ a *ₘ p +ₘ ra := by
        have hm := basic_mul_le_mul (R := fun _ => PEmpty) hba (basic_le_refl p)
        rw [basic_mul_comm (Sₘ b), basic_mul_succ, basic_mul_comm p b] at hm
        exact basic_le_trans hm (basic_le_add_right (a *ₘ p) ra)
      exact (basic_lt_of_lt_of_le (basic_add_lt_add_left hrb) h2).2 h.symm
  have hq : q₁ = q₂ := basic_le_antisymm (hle q₁ q₂ r₁ r₂ hr₁ hr₂ heq)
    (hle q₂ q₁ r₂ r₁ hr₂ hr₁ heq.symm)
  refine ⟨hq, basic_add_right_cancel (c := q₁ *ₘ p) ?_⟩
  rw [basic_add_comm r₁, basic_add_comm r₂, heq, hq]

/-- Doubling the divisor in Euclidean division halves the quotient (`BASIC`). -/
theorem basic_divMod_double {X p q r : M} (hr : r <ₘ p) (hX : X = q *ₘ p +ₘ r) :
    ∃ r' : M, r' <ₘ t₀ *ₘ p ∧ X = halfₘ q *ₘ (t₀ *ₘ p) +ₘ r' := by
  set hq := halfₘ q
  rcases (basic_half_eq_iff (R := fun _ => PEmpty) q hq).mp rfl with hev | hod
  · refine ⟨r, basic_lt_of_lt_of_le hr (basic_two_mul (R := fun _ => PEmpty) p ▸
      basic_le_add_right p p), ?_⟩
    rw [basic_mul_assoc, basic_mul_comm hq t₀, hev, hX]
  · refine ⟨p +ₘ r, basic_two_mul (R := fun _ => PEmpty) p ▸ basic_add_lt_add_left hr, ?_⟩
    rw [hX, ← hod, basic_mul_comm (Sₘ (t₀ *ₘ hq)), basic_mul_succ, basic_mul_comm p (t₀ *ₘ hq),
      ← basic_add_assoc, basic_mul_assoc hq t₀ p, basic_mul_comm hq t₀]

/-- `⌊(a + 2b) / 2⌋ = ⌊a / 2⌋ + b` and parity preservation in every model of `BASIC`. -/
theorem basic_half_add_two_mul (a b : M) :
    halfₘ (a +ₘ t₀ *ₘ b) = halfₘ a +ₘ b ∧
      ((a +ₘ t₀ *ₘ b = Sₘ (t₀ *ₘ halfₘ (a +ₘ t₀ *ₘ b))) ↔ a = Sₘ (t₀ *ₘ halfₘ a)) := by
  have hh : halfₘ (a +ₘ t₀ *ₘ b) = halfₘ a +ₘ b :=
    (basic_half_eq_iff (R := fun _ => PEmpty) (a +ₘ t₀ *ₘ b) (halfₘ a +ₘ b)).mpr (by
      rw [basic_mul_add]
      rcases (basic_half_eq_iff (R := fun _ => PEmpty) a (halfₘ a)).mp rfl with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [← basic_succ_add, h]))
  refine ⟨hh, ?_⟩
  rw [hh, basic_mul_add, ← basic_succ_add]
  exact ⟨fun h => basic_add_right_cancel h, fun h => congrArg (· +ₘ t₀ *ₘ b) h⟩

private lemma snoc_zero' {α : Type*} {n} (xs : Fin (n + 1) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 0 = xs 0 := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
private lemma snoc_one' {α : Type*} {n} (xs : Fin (n + 2) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 1 = xs 1 := by rw [← Fin.castSucc_one, Fin.snoc_castSucc]
private lemma snoc_two' {α : Type*} {n} (xs : Fin (n + 3) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 2 = xs 2 := by
  rw [show (2 : Fin (n + 4)) = (2 : Fin (n + 3)).castSucc from rfl, Fin.snoc_castSucc]
private lemma snoc_three' {α : Type*} {n} (xs : Fin (n + 4) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 3 = xs 3 := by
  rw [show (3 : Fin (n + 5)) = (3 : Fin (n + 4)).castSucc from rfl, Fin.snoc_castSucc]

end BasicExtra

/-- The logarithmic number sort `Log(M) = { x ∈ M | ∃ y ∈ M, x = |y| }` of an `L_{S_2}`-structure
([CookNguyen2010], §8H Definition 8.108). -/
abbrev Log (M : Type u) [ls2Lang.Structure M] : Type u :=
  { x : M // ∃ y : M, x = lenVal (R := fun _ => PEmpty) y }

/-- Semantic power of two `2^x = 1 # w` for `x = |w| ∈ Log(M)`. -/
noncomputable def pow2M {M : Type u} [ls2Lang.Structure M] (x : Log M) : M :=
  smashVal (R := fun _ => PEmpty) (sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty)))
    x.property.choose

/-- Semantic `y`-th bit predicate `Bit(y, X) = 1` in `M` for `y ∈ Log(M)`
([CookNguyen2010], §8H Definition 8.108). -/
def bitM {M : Type u} [ls2Lang.Structure M] (X : M) (y : Log M) : Prop :=
  ∃ q r : M, ltRel (R := fun _ => PEmpty) r (pow2M y) ∧
    X = addVal (R := fun _ => PEmpty) (mulVal (R := fun _ => PEmpty) q (pow2M y)) r ∧
    q = sVal (R := fun _ => PEmpty) (mulVal (R := fun _ => PEmpty)
      (sVal (R := fun _ => PEmpty) (sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))))
      (halfVal (R := fun _ => PEmpty) q))

/-- Defining equation of `bitM`. -/
theorem bitM_iff {M : Type u} [ls2Lang.Structure M] (X : M) (y : Log M) :
    bitM X y ↔ ∃ q r : M, r <ₘ pow2M y ∧ X = q *ₘ pow2M y +ₘ r ∧ q = Sₘ (t₀ *ₘ halfₘ q) :=
  Iff.rfl

/-- `pow2M x = 1 # w` for any witness `w` with `|w| = x` in every model of `BASIC`. -/
theorem pow2M_eq_one_smash {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory]
    (x : Log M) {w : M} (hw : lenVal (R := fun _ => PEmpty) w = x.val) :
    pow2M x = smashVal (R := fun _ => PEmpty)
      (sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))) w := by
  unfold pow2M
  rw [basic_smash_comm o₀, basic_smash_comm o₀ w]
  exact basic_smash_congr_len (x.property.choose_spec.symm.trans hw.symm)

/-- Binary length of `pow2M x` is `S(x)` in every model of `BASIC`. -/
@[simp, scoped grind =]
theorem len_pow2M {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory] (x : Log M) :
    lenVal (R := fun _ => PEmpty) (pow2M x) = sVal (R := fun _ => PEmpty) x.val := by
  rw [pow2M, basic_len_smash, basic_len_one, basic_one_mul, ← x.property.choose_spec]

/-- `0 < 2^x` in every model of `BASIC`. -/
theorem zero_lt_pow2M {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory] (x : Log M) :
    (z₀ : M) <ₘ pow2M x :=
  ⟨basic_zero_le _, fun e => by
    have h1 : o₀ ≤ₘ pow2M x := basic_one_le_one_smash x.property.choose
    rw [← e] at h1
    exact (basic_lt_succ_self (z₀ : M)).2 (basic_le_antisymm (basic_zero_le o₀) h1)⟩

/-- `pow2M 0 = 1` in every model of `BASIC`. -/
theorem pow2M_zero {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory]
    (h0 : ∃ y : M, zVal (R := fun _ => PEmpty) = lenVal (R := fun _ => PEmpty) y) :
    pow2M ⟨zVal (R := fun _ => PEmpty), h0⟩ =
      sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty)) := by
  rw [pow2M_eq_one_smash _ (basic_len_zero (R := fun _ => PEmpty)), basic_smash_comm,
    basic_zero_smash]

/-- `pow2M (x + y) = pow2M x · pow2M y` in every model of `BASIC`. -/
theorem pow2M_add {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory]
    (x y : Log M) (hxy : ∃ w : M, addVal (R := fun _ => PEmpty) x.val y.val =
      lenVal (R := fun _ => PEmpty) w) :
    pow2M ⟨addVal (R := fun _ => PEmpty) x.val y.val, hxy⟩ =
      mulVal (R := fun _ => PEmpty) (pow2M x) (pow2M y) := by
  obtain ⟨wx, hwx⟩ := x.property
  obtain ⟨wy, hwy⟩ := y.property
  obtain ⟨wxy, hwxy⟩ := hxy
  rw [pow2M_eq_one_smash ⟨x.val +ₘ y.val, ⟨wxy, hwxy⟩⟩ hwxy.symm, pow2M_eq_one_smash x hwx.symm,
    pow2M_eq_one_smash y hwy.symm, basic_smash_comm o₀ wxy, basic_smash_comm o₀ wx,
    basic_smash_comm o₀ wy]
  exact basic_smash_add_len (by rw [← hwxy, ← hwx, ← hwy])

/-- `a < b → 2^a < 2^b` in every model of `BASIC`. -/
theorem pow2M_lt_of_lt {M : Type u} [ls2Lang.Structure M] [M ⊨ basicTheory] {a b : Log M}
    (hab : a.val <ₘ b.val) : pow2M a <ₘ pow2M b := by
  have hlen : lenₘ (pow2M a) <ₘ lenₘ (pow2M b) := by
    rw [len_pow2M, len_pow2M]
    exact basic_lt_of_le_of_lt ((basic_lt_iff_succ_le a.val b.val).mp hab) (basic_lt_succ_self _)
  exact ⟨basic_le_of_len_lt hlen, fun e => hlen.2 (congrArg lenₘ e)⟩

/-- `Bit(y, X) → y < |X|` in every model of `BASIC` (`2-BASIC` axiom `L1`). -/
theorem bitM_lt_len {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ basicTheory]
    (X : M) (y : Log M) (h : bitM X y) : y.val <ₘ lenₘ X := by
  obtain ⟨q, r, _, hX, hodd⟩ := (bitM_iff X y).mp h
  have h1q : o₀ ≤ₘ q := (basic_one_le_iff_ne_zero q).mpr (hodd ▸ basic_succ_ne_zero _)
  have hpX : pow2M y ≤ₘ X := by
    have h1 : pow2M y ≤ₘ q *ₘ pow2M y := by
      simpa only [basic_one_mul] using
        basic_mul_le_mul (R := fun _ => PEmpty) h1q (basic_le_refl (pow2M y))
    exact hX.symm ▸ basic_le_trans h1 (basic_le_add_right (q *ₘ pow2M y) r)
  refine (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mp fun hle => ?_
  have hXlt : X <ₘ pow2M y := basic_lt_of_lt_of_le (basic_lt_one_smash X)
    (basic_one_smash_le_of_len_le (y.property.choose_spec ▸ hle))
  exact (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr hXlt hpX

/-- Every bit of `0` is false in every model of `BASIC`. -/
@[simp]
theorem bitM_zero {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ basicTheory] (y : Log M) :
    ¬ bitM (z₀ : M) y := fun h =>
  (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr
    (basic_len_zero (R := fun _ => PEmpty) (M := M) ▸ bitM_lt_len (z₀ : M) y h) (basic_zero_le _)

/-- Closure of `Log(M)` under multiplication in every model of `BASIC`. -/
theorem log_mul_mem {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ basicTheory] (x y : Log M) :
    ∃ w : M, x.val *ₘ y.val = lenₘ w := by
  obtain ⟨wx, hwx⟩ := x.property
  obtain ⟨wy, hwy⟩ := y.property
  have hne : wx #ₘ wy ≠ z₀ := fun h =>
    basic_succ_ne_zero _ (by simpa only [basic_len_smash, basic_len_zero] using congrArg lenₘ h)
  refine ⟨halfₘ (wx #ₘ wy), basic_succ_inj ?_⟩
  rw [← basic_len_eq_succ_len_half (R := fun _ => PEmpty) hne, basic_len_smash, ← hwx, ← hwy]

section S12ModelProps
variable {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ s2Theory 1]

/-- Every model of `S^1_2` models `BASIC`. -/
theorem s1_basic : M ⊨ basicTheory := Theory.Model.mono hM Set.subset_union_left

/-- `Σ^b_1-PIND` in every model of `S^1_2`. -/
theorem s1_pind {k : ℕ} (φ : ls2Lang.Formula (Unit ⊕ Fin k)) (hφ : SingleSorted.IsSigmaB 1 φ)
    (p : Fin k → M) (h0 : φ.Realize (Sum.elim (fun _ => z₀) p))
    (hs : ∀ x : M, φ.Realize (Sum.elim (fun _ => halfₘ x) p) → φ.Realize (Sum.elim (fun _ => x) p))
    (y : M) : φ.Realize (Sum.elim (fun _ => y) p) :=
  (realize_pindAxiom φ).mp ((Theory.model_iff _).mp hM _
    (Set.mem_union_right _ ⟨k, φ, hφ, rfl⟩)) p h0 hs y

/-- `Σ^b_1-LIND` in every model of `S^1_2`. -/
theorem s1_lind {k : ℕ} (φ : ls2Lang.Formula (Unit ⊕ Fin k)) (hφ : SingleSorted.IsSigmaB 1 φ)
    (p : Fin k → M) (h0 : φ.Realize (Sum.elim (fun _ => z₀) p))
    (hs : ∀ x : M, φ.Realize (Sum.elim (fun _ => x) p) → φ.Realize (Sum.elim (fun _ => Sₘ x) p))
    (a : M) : φ.Realize (Sum.elim (fun _ => lenₘ a) p) :=
  (realize_lindAxiom φ).mp ((Theory.model_iff _).mp
    (s2Rel_models_lind (R := fun _ => PEmpty) (M := M)) _
    (Set.mem_union_right _ ⟨k, φ, hφ, rfl⟩)) p h0 hs a

/-- `Σ^b_1-LMAX` in every model of `S^1_2`. -/
theorem s1_lmax {k : ℕ} (φ : ls2Lang.Formula (Unit ⊕ Fin k)) (hφ : SingleSorted.IsSigmaB 1 φ)
    (a : M) (p : Fin k → M)
    (hex : ∃ x : M, x ≤ₘ lenₘ a ∧ φ.Realize (Sum.elim (fun _ => x) p)) :
    ∃ x : M, x ≤ₘ lenₘ a ∧ φ.Realize (Sum.elim (fun _ => x) p) ∧
      ∀ y : M, y ≤ₘ lenₘ a → x <ₘ y → ¬ φ.Realize (Sum.elim (fun _ => y) p) :=
  (realize_lmaxAxiom φ).mp
    ((Theory.model_iff _).mp (s2Rel_models_lmax (R := fun _ => PEmpty) (M := M)) _
    (Set.mem_union_right _ ⟨k, φ, hφ, rfl⟩)) a p hex

/-- Downward closure of `Log(M)`: `x ≤ |w| → ∃ u ≤ 1 # w, |u| = x` in every `M ⊨ S^1_2`. -/
theorem log_downward_closed {w x : M} (hx : x ≤ₘ lenₘ w) :
    ∃ u : M, u ≤ₘ o₀ #ₘ w ∧ lenₘ u = x := by
  have _ : M ⊨ basicTheory := s1_basic
  let vK {n} : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin n) := Term.var (Sum.inl (Sum.inl ()))
  let vW {n} : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin n) := Term.var (Sum.inl (Sum.inr 0))
  let vX {n} : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin (n + 1)) := Term.var (Sum.inr 0)
  let vU : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let φ : ls2Lang.Formula (Unit ⊕ Fin 1) :=
    ls2SBAll vW (ls2LeBD vX vK ⟹ ls2BEx (ls2Smash (ls2Succ ls2Zero) vW) ((ls2Len vU).bdEqual vX))
  have hreal (k : M) : φ.Realize (Sum.elim (fun _ => k) ![w]) ↔
      ∀ z : M, z ≤ₘ lenₘ w → z ≤ₘ k → ∃ u : M, u ≤ₘ o₀ #ₘ w ∧ lenₘ u = z := by
    rw [Formula.Realize]
    fo_simp [φ, vK, vW, vX, vU, Fin.snoc_last, snoc_zero']
  exact (hreal (lenₘ w)).mp (s1_lind φ (.sbAll _ (.imp (.rel _ _) (.bEx _ (.equal _ _))))
    ![w] ((hreal _).mpr fun z _ hz0 => ⟨z₀, basic_zero_le _, by
      rw [basic_len_zero, basic_le_antisymm hz0 (basic_zero_le z)]⟩)
    (fun k ih => (hreal _).mpr fun z hzw hzk1 => by
      by_cases heq : z = Sₘ k
      · obtain ⟨u, _, hu⟩ := (hreal k).mp ih k
          (basic_le_trans (basic_le_succ_of_le (basic_le_refl k)) (heq ▸ hzw)) (basic_le_refl k)
        refine ⟨Sₘ (t₀ *ₘ u), basic_le_of_len_lt ?_, by rw [basic_len_succ_two_mul, hu, heq]⟩
        rw [basic_len_succ_two_mul, hu, basic_len_smash, basic_len_one, basic_one_mul]
        exact basic_lt_of_le_of_lt (heq ▸ hzw) (basic_lt_succ_self _)
      · exact (hreal k).mp ih z hzw (basic_le_of_lt_succ ⟨hzk1, heq⟩)) w) x hx hx

/-- Every nonzero element has a predecessor in every model of `S^1_2`. -/
theorem s1_exists_pred {x : M} (hx : x ≠ z₀) : ∃ u : M, u ≤ₘ x ∧ Sₘ u = x := by
  have _ : M ⊨ basicTheory := s1_basic
  let vX {n} : ls2Lang.Term ((Unit ⊕ Fin 0) ⊕ Fin n) := Term.var (Sum.inl (Sum.inl ()))
  let φ : ls2Lang.Formula (Unit ⊕ Fin 0) :=
    vX.bdEqual ls2Zero ⊔ ls2BEx vX ((ls2Succ (Term.var (Sum.inr 0))).bdEqual vX)
  have hreal (y : M) : φ.Realize (Sum.elim (fun _ => y) Fin.elim0) ↔
      y = z₀ ∨ ∃ u : M, u ≤ₘ y ∧ Sₘ u = y := by
    rw [Formula.Realize]
    fo_simp [φ, vX, Fin.snoc_last]
  refine ((hreal x).mp (s1_pind φ (.sup (.equal _ _) (.bEx _ (.equal _ _))) Fin.elim0
    ((hreal _).mpr (Or.inl rfl)) (fun y ih => (hreal _).mpr ?_) x)).resolve_left hx
  by_cases hy0 : y = z₀
  · exact Or.inl hy0
  · set hy := halfₘ y
    rcases (basic_half_eq_iff (R := fun _ => PEmpty) y hy).mp rfl with hev | hod
    · have hh0 : hy ≠ z₀ := fun h => hy0 ((by rwa [h, basic_mul_zero] at hev : z₀ = y).symm)
      obtain ⟨u, _, hu⟩ := ((hreal _).mp ih).resolve_left hh0
      have h2u : Sₘ (Sₘ (t₀ *ₘ u)) = y := by
        rw [← hev, ← hu, basic_mul_succ, basic_two_mul, basic_add_succ, basic_add_succ,
          basic_add_zero, ← basic_two_mul]
      exact Or.inr ⟨Sₘ (t₀ *ₘ u), h2u ▸ basic_le_succ_of_le (basic_le_refl _), h2u⟩
    · exact Or.inr ⟨t₀ *ₘ hy, hod ▸ basic_le_succ_of_le (basic_le_refl _), hod⟩

/-- `x ≠ 0 → 1 # ⌊x / 2⌋ ≤ x` in every model of `S^1_2`. -/
theorem s1_one_smash_half_le {x : M} (hx : x ≠ z₀) : o₀ #ₘ halfₘ x ≤ₘ x := by
  have _ : M ⊨ basicTheory := s1_basic
  let vX : ls2Lang.Term ((Unit ⊕ Fin 0) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl ()))
  let φ : ls2Lang.Formula (Unit ⊕ Fin 0) :=
    vX.bdEqual ls2Zero ⊔ ls2LeBD (ls2Smash (ls2Succ ls2Zero) (ls2Half vX)) vX
  have hreal (y : M) : φ.Realize (Sum.elim (fun _ => y) Fin.elim0) ↔
      y = z₀ ∨ o₀ #ₘ halfₘ y ≤ₘ y := by
    rw [Formula.Realize]
    fo_simp [φ, vX]
  refine ((hreal x).mp (s1_pind φ (.sup (.equal _ _) (.rel _ _)) Fin.elim0
    ((hreal _).mpr (Or.inl rfl)) (fun y ih => (hreal _).mpr ?_) x)).resolve_left hx
  by_cases hy0 : y = z₀
  · exact Or.inl hy0
  · refine Or.inr ?_
    by_cases hh0 : halfₘ y = z₀
    · rw [hh0, basic_smash_comm, basic_zero_smash]
      exact (basic_one_le_iff_ne_zero y).mpr hy0
    · set hy := halfₘ y
      rw [basic_one_smash_eq_two_mul_half (R := fun _ => PEmpty) hh0]
      have h2 := basic_mul_le_mul (R := fun _ => PEmpty) (basic_le_refl t₀)
        (((hreal _).mp ih).resolve_left hh0)
      rcases (basic_half_eq_iff (R := fun _ => PEmpty) y hy).mp rfl with hev | hod
      · exact hev ▸ h2
      · exact basic_le_trans h2 (hod ▸ basic_le_succ_of_le (basic_le_refl _))

/-- Euclidean division by `1 # w` in every model of `S^1_2`. -/
theorem s1_divMod_one_smash (X w : M) :
    ∃ q : M, q ≤ₘ X ∧ ∃ r : M, r <ₘ o₀ #ₘ w ∧ X = q *ₘ (o₀ #ₘ w) +ₘ r := by
  have _ : M ⊨ basicTheory := s1_basic
  let vW {n} : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin n) := Term.var (Sum.inl (Sum.inl ()))
  let vX {n} : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin n) := Term.var (Sum.inl (Sum.inr 0))
  let vQ {n} : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin (n + 1)) := Term.var (Sum.inr 0)
  let vR : ls2Lang.Term ((Unit ⊕ Fin 1) ⊕ Fin 2) := Term.var (Sum.inr 1)
  let pT {n} := ls2Smash (ls2Succ ls2Zero) (vW (n := n))
  let φ : ls2Lang.Formula (Unit ⊕ Fin 1) :=
    ls2BEx vX (ls2BEx pT ((ls2LeBD vR pT ⊓ ∼(vR.bdEqual pT)) ⊓
      vX.bdEqual (ls2Add (ls2Mul vQ pT) vR)))
  have hreal (u : M) : φ.Realize (Sum.elim (fun _ => u) ![X]) ↔
      ∃ q : M, q ≤ₘ X ∧ ∃ r : M, r <ₘ o₀ #ₘ u ∧ X = q *ₘ (o₀ #ₘ u) +ₘ r := by
    rw [Formula.Realize]
    fo_simp [φ, vW, vX, vQ, vR, pT, ltRel, Fin.snoc_last, snoc_zero']
    exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
      ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h1, h2⟩⟩
  refine (hreal w).mp (s1_pind φ
    (.bEx _ (.bEx _ (.inf (.inf (.rel _ _) (.not (.equal _ _))) (.equal _ _)))) ![X]
    ((hreal _).mpr ⟨X, basic_le_refl X, z₀, ?_, ?_⟩) (fun u ih => (hreal _).mpr ?_) w)
  · rw [basic_smash_comm, basic_zero_smash]
    exact ⟨basic_zero_le _, (basic_succ_ne_zero z₀).symm⟩
  · rw [basic_smash_comm, basic_zero_smash, basic_mul_one, basic_add_zero]
  · by_cases hu0 : u = z₀
    · rw [hu0, basic_smash_comm, basic_zero_smash]
      exact ⟨X, basic_le_refl X, z₀, ⟨basic_zero_le _, (basic_succ_ne_zero z₀).symm⟩, by
        rw [basic_mul_one, basic_add_zero]⟩
    · obtain ⟨q, hqX, r, hr, hX⟩ := (hreal _).mp ih
      have hp : o₀ #ₘ u = t₀ *ₘ (o₀ #ₘ halfₘ u) :=
        basic_one_smash_eq_two_mul_half (R := fun _ => PEmpty) hu0
      obtain ⟨r', hr', hX'⟩ := basic_divMod_double hr hX
      exact ⟨halfₘ q, basic_le_trans (basic_half_le q) hqX, r', hp.symm ▸ hr', hp.symm ▸ hX'⟩

/-- Euclidean division by `pow2M p` in every model of `S^1_2`. -/
theorem s1_divMod_pow2 (X : M) (p : Log M) :
    ∃ q : M, q ≤ₘ X ∧ ∃ r : M, r <ₘ pow2M p ∧ X = q *ₘ pow2M p +ₘ r :=
  s1_divMod_one_smash X p.property.choose

/-- Alternative universal characterization of `bitM` in every model of `S^1_2`. -/
theorem bitM_iff_forall (X : M) (y : Log M) :
    bitM X y ↔ ∀ q r : M, r <ₘ pow2M y → X = q *ₘ pow2M y +ₘ r → q = Sₘ (t₀ *ₘ halfₘ q) := by
  have _ : M ⊨ basicTheory := s1_basic
  refine ⟨fun ⟨q₁, r₁, hr₁, hX₁, hodd⟩ q₂ r₂ hr₂ hX₂ =>
      (basic_divMod_unique hr₁ hr₂ (hX₁.symm.trans hX₂)).1 ▸ hodd,
    fun hall => by
      obtain ⟨q, _, r, hr, hX⟩ := s1_divMod_pow2 X y
      exact ⟨q, r, hr, hX, hall q r hr hX⟩⟩

/-- `y + 1 = |X| → Bit(y, X)` in every model of `S^1_2` (`2-BASIC` axiom `L2`). -/
theorem bitM_of_succ_eq_len (X : M) (y : Log M) (h : Sₘ y.val = lenₘ X) : bitM X y := by
  have _ : M ⊨ basicTheory := s1_basic
  have hX0 : X ≠ z₀ := fun e => basic_succ_ne_zero _ (h.trans (e ▸ basic_len_zero))
  have hp : pow2M y = o₀ #ₘ halfₘ X := pow2M_eq_one_smash y
    (basic_succ_inj ((basic_len_eq_succ_len_half (R := fun _ => PEmpty) hX0).symm.trans h.symm))
  have hge : pow2M y ≤ₘ X := hp ▸ s1_one_smash_half_le hX0
  have hlt2 : X <ₘ t₀ *ₘ pow2M y := by
    rw [hp, ← basic_one_smash_eq_two_mul_half (R := fun _ => PEmpty) hX0]
    exact basic_lt_one_smash X
  obtain ⟨q, _, r, hr, hX⟩ := s1_divMod_pow2 X y
  have hq1 : q = o₀ := basic_le_antisymm
    (basic_le_of_lt_succ ((basic_not_le_iff_lt _ _).mp fun h2q =>
      ((basic_not_le_iff_lt _ _).mpr hlt2) (hX.symm ▸ basic_le_trans
        (basic_mul_le_mul (R := fun _ => PEmpty) h2q (basic_le_refl _)) (basic_le_add_right _ r))))
    ((basic_one_le_iff_ne_zero q).mpr fun e => ((basic_not_le_iff_lt _ _).mpr hr) (by
      rw [e, basic_zero_mul, basic_zero_add] at hX
      exact hX ▸ hge))
  refine ⟨q, r, hr, hX, ?_⟩
  have hh1 : halfₘ (o₀ : M) = z₀ := (basic_half_eq_iff (R := fun _ => PEmpty) o₀ z₀).mpr
    (Or.inr (by rw [basic_mul_zero]))
  rw [hq1, hh1, basic_mul_zero]

/-- If every set bit of `X` lies strictly below `b`, then `|X| ≤ b`. -/
theorem len_le_of_bitM_bound {X : M} {b : Log M}
    (h : ∀ j : Log M, bitM X j → j.val <ₘ b.val) : lenₘ X ≤ₘ b.val := by
  have _ : M ⊨ basicTheory := s1_basic
  refine Classical.byContradiction fun hn => ?_
  have hlt : b.val <ₘ lenₘ X := (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mp hn
  have hne : lenₘ X ≠ z₀ := fun e =>
    (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr (e ▸ hlt) (basic_zero_le b.val)
  obtain ⟨m, hml, hsm⟩ := s1_exists_pred (M := M) hne
  obtain ⟨um, _, hum⟩ := log_downward_closed (w := X) hml
  exact (basic_lt_of_lt_of_le (h ⟨m, um, hum.symm⟩ (bitM_of_succ_eq_len X ⟨m, um, hum.symm⟩ hsm))
    (basic_le_of_lt_succ (hsm.symm ▸ hlt))).2 rfl

/-- `r < 2^k → |r| ≤ k` in every model of `S^1_2`. -/
theorem len_le_of_lt_pow2M {r : M} {k : Log M} (hr : r <ₘ pow2M k) : lenₘ r ≤ₘ k.val := by
  have _ : M ⊨ basicTheory := s1_basic
  refine len_le_of_bitM_bound fun j hj => (basic_not_le_iff_lt _ _).mp fun hkj => ?_
  have hrne : r ≠ z₀ := fun e => bitM_zero j (e ▸ hj)
  have hle : k.val ≤ₘ lenₘ (halfₘ r) := basic_le_of_lt_succ
    (basic_len_eq_succ_len_half hrne ▸ basic_lt_of_le_of_lt hkj (bitM_lt_len r j hj))
  exact (basic_not_le_iff_lt _ _).mpr hr (basic_le_trans
    (basic_one_smash_le_of_len_le (k.property.choose_spec ▸ hle)) (s1_one_smash_half_le hrne))

/-- Closure of `Log(M)` under addition in every model of `S^1_2`. -/
theorem log_add_mem (x y : Log M) : ∃ w : M, x.val +ₘ y.val = lenₘ w := by
  have _ : M ⊨ basicTheory := s1_basic
  obtain ⟨wx, hwx⟩ := x.property
  obtain ⟨wy, hwy⟩ := y.property
  have hsx : Sₘ x.val = lenₘ (Sₘ (t₀ *ₘ wx)) := by rw [basic_len_succ_two_mul, ← hwx]
  have hsy : Sₘ y.val = lenₘ (Sₘ (t₀ *ₘ wy)) := by rw [basic_len_succ_two_mul, ← hwy]
  obtain ⟨wm, hwm⟩ := log_mul_mem ⟨Sₘ x.val, _, hsx⟩ ⟨Sₘ y.val, _, hsy⟩
  dsimp only at hwm
  have hle : x.val +ₘ y.val ≤ₘ lenₘ wm := by
    rw [← hwm, basic_mul_succ, basic_mul_comm (Sₘ x.val) y.val, basic_mul_succ, basic_add_succ]
    refine basic_le_trans ?_ (basic_le_succ_of_le (basic_le_refl _))
    rw [basic_add_comm (R := fun _ => PEmpty) x.val y.val]
    exact basic_add_le_add
      (basic_add_comm (R := fun _ => PEmpty) (y.val *ₘ x.val) y.val ▸
        basic_le_add_right y.val (y.val *ₘ x.val))
      (basic_le_refl x.val)
  obtain ⟨u, _, hu⟩ := log_downward_closed hle
  exact ⟨u, hu.symm⟩

/-- The sharp two-sorted `ℒ_A^2` interpretation `M^#` of any model `M ⊨ S^1_2`
([CookNguyen2010], §8H Definition 8.108). -/
noncomputable abbrev toTwoSortedL2 (M : Type u) [ls2Lang.Structure M] [M ⊨ s2Theory 1] :
    L2Interp.{u} where
  Num := Log M
  Str := M
  zero := ⟨z₀, z₀, (basic_len_zero (R := fun _ => PEmpty) (M := M) (hM := s1_basic)).symm⟩
  one := ⟨o₀, o₀, (basic_len_one (R := fun _ => PEmpty) (M := M) (hM := s1_basic)).symm⟩
  add x y := ⟨x.val +ₘ y.val, log_add_mem x y⟩
  mul x y := ⟨x.val *ₘ y.val, log_mul_mem (hM := s1_basic) x y⟩
  le x y := x.val ≤ₘ y.val
  len X := ⟨lenₘ X, X, rfl⟩
  bit X y := bitM X y

/-- `len` in `M^#` is `lenVal`. -/
@[simp, scoped grind =]
theorem toTwoSortedL2_len (X : M) : ((toTwoSortedL2 M).len X).val = lenₘ X := rfl

/-- `bit` in `M^#` is `bitM`. -/
@[simp, scoped grind =]
theorem toTwoSortedL2_bit (X : M) (y : Log M) : (toTwoSortedL2 M).bit X y ↔ bitM X y := Iff.rfl

/-- Strict order on `Log(M)` in `M^#` agrees with `<ₘ`. -/
@[simp, scoped grind =]
theorem toTwoSortedL2_lt_iff (x y : Log M) : (toTwoSortedL2 M).lt x y ↔ x.val <ₘ y.val :=
  and_congr_right fun _ => not_congr Subtype.ext_iff

private lemma s1_divMod_half_quot {X u q r : M} (hr : r <ₘ o₀ #ₘ u) (hX : X = q *ₘ (o₀ #ₘ u) +ₘ r) :
    ∃ r' : M, r' <ₘ o₀ #ₘ (Sₘ (t₀ *ₘ u)) ∧ X = halfₘ q *ₘ (o₀ #ₘ (Sₘ (t₀ *ₘ u))) +ₘ r' := by
  have _ : M ⊨ basicTheory := s1_basic
  have hp : o₀ #ₘ (Sₘ (t₀ *ₘ u)) = t₀ *ₘ (o₀ #ₘ u) := by
    rw [basic_one_smash_eq_two_mul_half (R := fun _ => PEmpty) (basic_succ_ne_zero _),
      (basic_half_eq_iff (R := fun _ => PEmpty) (Sₘ (t₀ *ₘ u)) u).mpr (Or.inr rfl)]
  obtain ⟨r', hr', hX'⟩ := basic_divMod_double hr hX
  exact ⟨r', hp.symm ▸ hr', hp.symm ▸ hX'⟩

private def quotDiffFormula : ls2Lang.Formula (Unit ⊕ Fin 2) :=
  let vK {n} : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin n) := Term.var (Sum.inl (Sum.inl ()))
  let vA {n} : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin n) := Term.var (Sum.inl (Sum.inr 0))
  let vB {n} : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin n) := Term.var (Sum.inl (Sum.inr 1))
  let vU {n} : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin (n + 1)) := Term.var (Sum.inr 0)
  let vQA {n} : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin (n + 2)) := Term.var (Sum.inr 1)
  let vRA {n} : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin (n + 3)) := Term.var (Sum.inr 2)
  let vQB {n} : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin (n + 4)) := Term.var (Sum.inr 3)
  let vRB : ls2Lang.Term ((Unit ⊕ Fin 2) ⊕ Fin 5) := Term.var (Sum.inr 4)
  let pU {n} := ls2Smash (ls2Succ ls2Zero) (vU (n := n))
  ls2BEx (ls2Smash (ls2Succ ls2Zero) vB) (ls2BEx vA (ls2BEx pU (ls2BEx vB (ls2BEx pU
    ((ls2Len vU).bdEqual vK ⊓ (ls2LeBD vRA pU ⊓ ∼(vRA.bdEqual pU)) ⊓
      (ls2LeBD vRB pU ⊓ ∼(vRB.bdEqual pU)) ⊓ vA.bdEqual (ls2Add (ls2Mul vQA pU) vRA) ⊓
      vB.bdEqual (ls2Add (ls2Mul vQB pU) vRB) ⊓ ∼(vQA.bdEqual vQB))))))

omit hM in
private lemma realize_quotDiffFormula (A B k : M) :
    quotDiffFormula.Realize (Sum.elim (fun _ => k) ![A, B]) ↔
      ∃ u : M, u ≤ₘ o₀ #ₘ B ∧ ∃ qA : M, qA ≤ₘ A ∧ ∃ rA : M, rA <ₘ o₀ #ₘ u ∧
        ∃ qB : M, qB ≤ₘ B ∧ ∃ rB : M, rB <ₘ o₀ #ₘ u ∧ lenₘ u = k ∧
          A = qA *ₘ (o₀ #ₘ u) +ₘ rA ∧ B = qB *ₘ (o₀ #ₘ u) +ₘ rB ∧ qA ≠ qB := by
  rw [Formula.Realize]
  fo_simp [quotDiffFormula, ltRel, Fin.snoc_last, snoc_zero', snoc_one', snoc_two', snoc_three',
    and_assoc]
  refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => exists_congr fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, qB, hqB, rB, _, h1, h2a, h2b, h3a, h3b, h4, h5, h6⟩
    exact ⟨h2a, h2b, qB, hqB, rB, h3a, h3b, h1, h4, h5, h6⟩
  · rintro ⟨h2a, h2b, qB, hqB, rB, h3a, h3b, h1, h4, h5, h6⟩
    exact ⟨h2a, qB, hqB, rB, h3a, h1, h2a, h2b, h3a, h3b, h4, h5, h6⟩

private lemma quotDiff_bits_eq_above {A B m : M} (hAB : A ≤ₘ B)
    (hmax : ∀ y : M, y ≤ₘ lenₘ B → m <ₘ y →
      ¬ quotDiffFormula.Realize (Sum.elim (fun _ => y) ![A, B]))
    (j : Log M) (hmj : m <ₘ j.val) : bitM A j ↔ bitM B j := by
  have _ : M ⊨ basicTheory := s1_basic
  by_cases hjB : j.val ≤ₘ lenₘ B
  · obtain ⟨uj, hujB, huj⟩ := log_downward_closed hjB
    obtain ⟨qAj, hqAj, rAj, hrAj, hAj⟩ := s1_divMod_one_smash A uj
    obtain ⟨qBj, hqBj, rBj, hrBj, hBj⟩ := s1_divMod_one_smash B uj
    have hqeq : qAj = qBj := Classical.byContradiction fun hne => hmax j.val hjB hmj
      ((realize_quotDiffFormula A B j.val).mpr
        ⟨uj, hujB, qAj, hqAj, rAj, hrAj, qBj, hqBj, rBj, hrBj, huj, hAj, hBj, hne⟩)
    have hpj : pow2M j = o₀ #ₘ uj := pow2M_eq_one_smash j huj
    exact ⟨fun h => ⟨qBj, rBj, hpj ▸ hrBj, hpj ▸ hBj,
        hqeq ▸ (bitM_iff_forall A j).mp h qAj rAj (hpj ▸ hrAj) (hpj ▸ hAj)⟩,
      fun h => ⟨qAj, rAj, hpj ▸ hrAj, hpj ▸ hAj,
        hqeq.symm ▸ (bitM_iff_forall B j).mp h qBj rBj (hpj ▸ hrBj) (hpj ▸ hBj)⟩⟩
  · have hBj : lenₘ B <ₘ j.val := (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mp hjB
    exact iff_of_false
      (fun h => (basic_not_le_iff_lt _ _).mpr (basic_lt_of_le_of_lt (basic_len_mono hAB) hBj)
        (bitM_lt_len A j h).1)
      (fun h => (basic_not_le_iff_lt _ _).mpr hBj (bitM_lt_len B j h).1)

/-- Highest differing bit witness via `Σ^b_1-LMAX`: if `A <ₘ B`, then `A < B` in `M^#`. -/
theorem ltRel_imp_strLt {A B : M} (hAB : A <ₘ B) : (toTwoSortedL2 M).strLt A B := by
  have _ : M ⊨ basicTheory := s1_basic
  have hzlt : (z₀ : M) <ₘ o₀ #ₘ z₀ := by
    rw [basic_smash_comm, basic_zero_smash]
    exact ⟨basic_zero_le _, (basic_succ_ne_zero (R := fun _ => PEmpty) (M := M) z₀).symm⟩
  have h0 : quotDiffFormula.Realize (Sum.elim (fun _ => z₀) ![A, B]) :=
    (realize_quotDiffFormula A B z₀).mpr ⟨z₀, basic_zero_le _, A, basic_le_refl _, z₀, hzlt, B,
      basic_le_refl _, z₀, hzlt, basic_len_zero,
      by rw [basic_smash_comm, basic_zero_smash, basic_mul_one, basic_add_zero],
      by rw [basic_smash_comm, basic_zero_smash, basic_mul_one, basic_add_zero], hAB.2⟩
  obtain ⟨m, hmB, hφm, hmax⟩ := s1_lmax quotDiffFormula
    (.bEx _ (.bEx _ (.bEx _ (.bEx _ (.bEx _ (.inf (.inf (.inf (.inf (.inf (.equal _ _)
      (.inf (.rel _ _) (.not (.equal _ _)))) (.inf (.rel _ _) (.not (.equal _ _))))
      (.equal _ _)) (.equal _ _)) (.not (.equal _ _)))))))) B ![A, B] ⟨z₀, basic_zero_le _, h0⟩
  obtain ⟨u, _, qA, hqAA, rA, hrA, qB, hqBB, rB, hrB, hu, hA, hB, hqne⟩ :=
    (realize_quotDiffFormula A B m).mp hφm
  have hmlt : m <ₘ lenₘ B := ⟨hmB, fun e => hqne (by
    have hq0 (X q r : M) (hr : r <ₘ o₀ #ₘ u) (hX : X = q *ₘ (o₀ #ₘ u) +ₘ r)
        (hXB : lenₘ X ≤ₘ lenₘ B) : q = z₀ :=
      (basic_divMod_unique hr (basic_lt_of_lt_of_le (basic_lt_one_smash X)
        (basic_one_smash_le_of_len_le (hu.symm ▸ e ▸ hXB)))
        (hX.symm.trans (by rw [basic_zero_mul, basic_zero_add]))).1
    exact (hq0 A qA rA hrA hA (basic_len_mono hAB.1)).trans
      (hq0 B qB rB hrB hB (basic_le_refl _)).symm)⟩
  obtain ⟨rA', hrA', hA'⟩ := s1_divMod_half_quot hrA hA
  obtain ⟨rB', hrB', hB'⟩ := s1_divMod_half_quot hrB hB
  have hhalfEq : halfₘ qA = halfₘ qB := Classical.byContradiction fun hne => by
    have hsmB := (basic_lt_iff_succ_le (R := fun _ => PEmpty) m (lenₘ B)).mp hmlt
    have hu'B : Sₘ (t₀ *ₘ u) ≤ₘ o₀ #ₘ B := basic_le_of_len_lt (by
      rw [basic_len_succ_two_mul, hu, basic_len_smash, basic_len_one, basic_one_mul]
      exact basic_lt_of_le_of_lt hsmB (basic_lt_succ_self _))
    exact hmax (Sₘ m) hsmB (basic_lt_succ_self m) ((realize_quotDiffFormula A B (Sₘ m)).mpr
      ⟨Sₘ (t₀ *ₘ u), hu'B, halfₘ qA, basic_le_trans (basic_half_le qA) hqAA, rA', hrA',
       halfₘ qB, basic_le_trans (basic_half_le qB) hqBB, rB', hrB',
       by rw [basic_len_succ_two_mul, hu], hA', hB', hne⟩)
  let mLog : Log M := ⟨m, u, hu.symm⟩
  have hpm : pow2M mLog = o₀ #ₘ u := pow2M_eq_one_smash mLog hu
  rcases (basic_half_eq_iff (R := fun _ => PEmpty) qA (halfₘ qA)).mp rfl with hAe | hAo <;>
    rcases (basic_half_eq_iff (R := fun _ => PEmpty) qB (halfₘ qB)).mp rfl with hBe | hBo
  · exact absurd (hAe.symm.trans ((congrArg (t₀ *ₘ ·) hhalfEq).trans hBe)) hqne
  · exact ⟨mLog, fun h => (basic_lt_succ_self (t₀ *ₘ halfₘ qA)).2
        (hAe.trans ((bitM_iff_forall A mLog).mp h qA rA (hpm ▸ hrA) (hpm ▸ hA))),
      ⟨qB, rB, hpm ▸ hrB, hpm ▸ hB, hBo.symm⟩,
      fun j hj => quotDiff_bits_eq_above hAB.1 hmax j ((toTwoSortedL2_lt_iff _ _).mp hj)⟩
  · have hBA : B <ₘ A := by
      have hq : qA = Sₘ qB := by rw [← hAo, ← hBe, hhalfEq]
      rw [hA, hB, hq, basic_mul_comm (Sₘ qB), basic_mul_succ, basic_mul_comm (o₀ #ₘ u) qB]
      exact basic_lt_of_lt_of_le (basic_add_lt_add_left hrB) (basic_le_add_right _ rA)
    exact absurd hAB.1 ((basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr hBA)
  · exact absurd (hAo.symm.trans ((congrArg (fun t => Sₘ (t₀ *ₘ t)) hhalfEq).trans hBo)) hqne

private theorem toTwoSortedTwoBasic_se (X Y : M)
    (hlen : (toTwoSortedL2 M).len X = (toTwoSortedL2 M).len Y)
    (hbits : ∀ j : Log M, (toTwoSortedL2 M).lt j ((toTwoSortedL2 M).len X) →
      (bitM X j ↔ bitM Y j)) : X = Y := by
  have _ : M ⊨ basicTheory := s1_basic (M := M)
  have hlen' : lenₘ X = lenₘ Y := congrArg Subtype.val hlen
  have hbitAll (j : Log M) : bitM X j ↔ bitM Y j := by
    by_cases hj : j.val <ₘ lenₘ X
    · exact hbits j ((toTwoSortedL2_lt_iff _ _).mpr hj)
    · have hle : lenₘ X ≤ₘ j.val :=
        (basic_le_total (R := fun _ => PEmpty) (lenₘ X) j.val).elim (fun h =>
          (em (j.val = lenₘ X)).elim (fun e => e ▸ basic_le_refl _)
            (fun hne => absurd ⟨h, hne⟩ hj)) id
      exact iff_of_false
        (fun h => (bitM_lt_len X j h).2 (basic_le_antisymm (bitM_lt_len X j h).1 hle))
        (fun h => (bitM_lt_len Y j h).2 (basic_le_antisymm (bitM_lt_len Y j h).1 (hlen' ▸ hle)))
  by_contra hne
  rcases basic_le_total (R := fun _ => PEmpty) X Y with hYX | hXY
  · obtain ⟨m, hnY, hX, _⟩ := ltRel_imp_strLt (M := M) ⟨hYX, Ne.symm hne⟩
    exact hnY ((hbitAll m).mp hX)
  · obtain ⟨m, hnX, hY, _⟩ := ltRel_imp_strLt (M := M) ⟨hXY, hne⟩
    exact hnX ((hbitAll m).mpr hY)

/-- `M^#` satisfies `2-BASIC` for every single-sorted model `M ⊨ S^1_2`
([CookNguyen2010], §8H Lemma 8.114). -/
@[expose] noncomputable def toTwoSortedTwoBasic (M : Type u) [ls2Lang.Structure M]
    [M ⊨ s2Theory 1] : TwoBasicModel.{u} where
  toL2Interp := toTwoSortedL2 M
  b1 x h := by
    have _ : M ⊨ basicTheory := s1_basic (M := M)
    exact basic_succ_ne_zero x.val
      (by simpa [toTwoSortedL2, basic_add_one] using congrArg Subtype.val h)
  b2 x y h := by
    have _ : M ⊨ basicTheory := s1_basic (M := M)
    exact Subtype.ext (basic_succ_inj (by
      simpa [toTwoSortedL2, basic_add_one] using congrArg Subtype.val h))
  b3 x := by exact Subtype.ext (basic_add_zero (hM := s1_basic (M := M)) x.val)
  b4 x y := by exact Subtype.ext (basic_add_assoc (hM := s1_basic (M := M)) x.val y.val o₀)
  b5 x := by exact Subtype.ext (basic_mul_zero (hM := s1_basic (M := M)) x.val)
  b6 x y := Subtype.ext (by
    have _ : M ⊨ basicTheory := s1_basic (M := M)
    change x.val *ₘ (y.val +ₘ o₀) = x.val *ₘ y.val +ₘ x.val
    rw [basic_add_one, basic_mul_succ])
  b7 x y h1 h2 := by exact Subtype.ext (basic_le_antisymm (hM := s1_basic (M := M)) h1 h2)
  b8 x y := by exact basic_le_add_right (hM := s1_basic (M := M)) x.val y.val
  b9 x := by exact basic_zero_le (hM := s1_basic (M := M)) x.val
  b10 x y := by
    exact (basic_le_total (R := fun _ => PEmpty) (hM := s1_basic (M := M)) x.val y.val).symm
  b11 x y := by
    have _ : M ⊨ basicTheory := s1_basic (M := M)
    rw [toTwoSortedL2_lt_iff]
    change x.val ≤ₘ y.val ↔ x.val <ₘ y.val +ₘ o₀
    rw [basic_add_one]
    exact ⟨fun h => basic_lt_of_le_of_lt h (basic_lt_succ_self y.val), basic_le_of_lt_succ⟩
  b12 {x} hx := by
    have _ : M ⊨ basicTheory := s1_basic (M := M)
    obtain ⟨u, hux, hsu⟩ := s1_exists_pred (M := M) (fun h => hx (Subtype.ext h))
    obtain ⟨wx, hwx⟩ := x.property
    obtain ⟨wu, _, hwu⟩ := log_downward_closed (M := M) (hwx ▸ hux)
    exact ⟨⟨u, wu, hwu.symm⟩, hux, Subtype.ext ((basic_add_one (R := fun _ => PEmpty) u).trans hsu)⟩
  l1 X y h := (toTwoSortedL2_lt_iff y ((toTwoSortedL2 M).len X)).mpr
    (bitM_lt_len (hM := s1_basic) X y h)
  l2 X y h := by
    exact bitM_of_succ_eq_len X y ((basic_add_one (R := fun _ => PEmpty)
      (hM := s1_basic (M := M)) y.val).symm.trans (congrArg Subtype.val h))
  se X Y hlen hbits := by exact toTwoSortedTwoBasic_se X Y hlen hbits

/-- Strict string order in `M^#` coincides with `<ₘ` in `M`. -/
@[simp, scoped grind =]
theorem toTwoSortedL2_strLt_iff (X Y : M) : (toTwoSortedL2 M).strLt X Y ↔ X <ₘ Y := by
  have _ : M ⊨ basicTheory := s1_basic
  refine ⟨fun h => ?_, ltRel_imp_strLt⟩
  rcases basic_le_total (R := fun _ => PEmpty) X Y with hYX | hXY
  · by_cases heq : Y = X
    · exact absurd (heq ▸ h) ((toTwoSortedL2 M).strLt_irrefl X)
    · exact absurd (ltRel_imp_strLt ⟨hYX, heq⟩) ((toTwoSortedTwoBasic M).strLt_asymm h)
  · exact ⟨hXY, fun e => (toTwoSortedL2 M).strLt_irrefl X (e ▸ h)⟩

/-- Weak string order in `M^#` coincides with `≤ₘ` in `M`. -/
@[simp, scoped grind =]
theorem toTwoSortedL2_strLe_iff (X Y : M) : (toTwoSortedL2 M).strLe X Y ↔ X ≤ₘ Y := by
  have _ : M ⊨ basicTheory := s1_basic
  simp only [L2Interp.strLe, toTwoSortedL2_strLt_iff, ltRel]
  exact ⟨fun h => h.elim (· ▸ basic_le_refl _) (·.1),
    fun h => (em (X = Y)).elim Or.inl fun hne => Or.inr ⟨h, hne⟩⟩

/-- String successor in `M^#` coincides with `Sₘ` in `M`. -/
@[simp, scoped grind =]
theorem toTwoSortedL2_isStrSucc_iff (X Y : M) :
    (toTwoSortedL2 M).IsStrSucc X Y ↔ Y = Sₘ X := by
  have _ : M ⊨ basicTheory := s1_basic
  simp only [L2Interp.IsStrSucc, toTwoSortedL2_strLt_iff, toTwoSortedL2_strLe_iff]
  exact ⟨fun ⟨hXY, hmin⟩ => basic_le_antisymm (hmin (Sₘ X) (basic_lt_succ_self X))
      ((basic_lt_iff_succ_le X Y).mp hXY),
    fun h => h ▸ ⟨basic_lt_succ_self X, fun _ hZ => (basic_lt_iff_succ_le X _).mp hZ⟩⟩

end S12ModelProps

end SharpModel

end

end Cslib.Logic.BoundedArithmetic.RSUV
