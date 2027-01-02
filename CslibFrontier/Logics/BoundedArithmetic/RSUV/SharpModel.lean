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
(Takeuti 1993; [CookNguyen2010], §8H.2 Exercise 8.107, Definition 8.108, and §8H.5 Exercise 8.126):

* `Log`, `pow2M`, `bitM`, `toTwoSortedL2`, `toTwoSortedTwoBasic`: the sharp interpretation `M^#`
  for any single-sorted model `M ⊨ S^1_2`, with `Num := Log(M) = { x ∈ M | ∃ y, x = |y| }`,
  `Str := M`, `len X := |X|`, and `bit X y := Bit(y, X) = 1`.
* Verification of all `2-BASIC` axioms (`toTwoSortedTwoBasic`) and coincidence of binary string
  order and string successor in `M^#` with `<`, `≤`, and `S` in `M`.

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.RSUV.Log`: logarithmic number sort `Log(M)`.
* `Cslib.Logic.BoundedArithmetic.RSUV.pow2M`, `bitM`: semantic power of two `2^x = 1 # w` and
  `y`-th bit predicate `Bit(y, X) = 1` in `M`.
* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2`, `toTwoSortedTwoBasic`: sharp two-sorted
  `ℒ_A^2` interpretation and `2-BASIC` model `M^#` for any `M ⊨ S^1_2`.

## Main results

* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedTwoBasic_toL2Interp`: underlying `ℒ_A^2`
  interpretation of the `2-BASIC` model `toTwoSortedTwoBasic M` is `toTwoSortedL2 M`.
* `Cslib.Logic.BoundedArithmetic.RSUV.bitM_lt_len`, `bitM_of_succ_eq_len`:
  `2-BASIC` axioms `L1` and `L2`.
* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2_strLt_iff`, `toTwoSortedL2_strLe_iff`,
  `toTwoSortedL2_isStrSucc_iff`: string order and successor in `M^#` coincide with `M`.

## References

* G. Takeuti, *RSUV Isomorphisms*, in *Arithmetic, Proof Theory, and Computational Complexity*
  (1993), pp. 364-386 (`Takeuti1993`); [S. Cook and P. Nguyen, *Logical Foundations of Proof
  Complexity*][CookNguyen2010] (September 3, 2008 author draft), §8H.2 Exercise 8.107, Definition
  8.108, and §8H.5 Exercise 8.126.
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

universe u

public section

/-! ### 1. Sharp Model Map `M ↦ M^#` and `2-BASIC` -/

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

private lemma snoc_two {α : Type*} {n} (xs : Fin (n + 3) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 2 = xs 2 := by
  rw [show (2 : Fin (n + 4)) = (2 : Fin (n + 3)).castSucc from rfl, Fin.snoc_castSucc]
private lemma snoc_three {α : Type*} {n} (xs : Fin (n + 4) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 3 = xs 3 := by
  rw [show (3 : Fin (n + 5)) = (3 : Fin (n + 4)).castSucc from rfl, Fin.snoc_castSucc]

/-- The logarithmic number sort `Log(M) = { x ∈ M | ∃ y ∈ M, x = |y| }` of an `L_{S_2}`-structure
([CookNguyen2010], §8H.2 Definition 8.108). -/
abbrev Log (M : Type u) [ls2Lang.Structure M] : Type u :=
  { x : M // ∃ y : M, x = lenVal (R := fun _ => PEmpty) y }

/-- Semantic power of two `2^x = 1 # w` for `x = |w| ∈ Log(M)`. -/
noncomputable def pow2M {M : Type u} [ls2Lang.Structure M] (x : Log M) : M :=
  smashVal (R := fun _ => PEmpty) (sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty)))
    x.property.choose

/-- Semantic `y`-th bit predicate `Bit(y, X) = 1` in `M` for `y ∈ Log(M)`
([CookNguyen2010], §8H.2 Exercise 8.107 and Definition 8.108). -/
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

private lemma log_mul_mem {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ basicTheory] (x y : Log M) :
    ∃ w : M, x.val *ₘ y.val = lenₘ w := by
  obtain ⟨wx, hwx⟩ := x.property
  obtain ⟨wy, hwy⟩ := y.property
  have hne : wx #ₘ wy ≠ z₀ := fun h =>
    basic_succ_ne_zero _ (by simpa only [basic_len_smash, basic_len_zero] using congrArg lenₘ h)
  refine ⟨halfₘ (wx #ₘ wy), basic_succ_inj (R := fun _ => PEmpty) ?_⟩
  rw [← basic_len_eq_succ_len_half (R := fun _ => PEmpty) hne, basic_len_smash, ← hwx, ← hwy]

section S12ModelProps
variable {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ s2Theory 1]

/-- Every model of `S^1_2` models `BASIC`. -/
theorem s1_basic : M ⊨ basicTheory := Theory.Model.mono hM Set.subset_union_left

private lemma s1_pind {k : ℕ} (φ : ls2Lang.Formula (Unit ⊕ Fin k)) (hφ : SingleSorted.IsSigmaB 1 φ)
    (p : Fin k → M) (h0 : φ.Realize (Sum.elim (fun _ => z₀) p))
    (hs : ∀ x : M, φ.Realize (Sum.elim (fun _ => halfₘ x) p) → φ.Realize (Sum.elim (fun _ => x) p))
    (y : M) : φ.Realize (Sum.elim (fun _ => y) p) :=
  (realize_pindAxiom φ).mp ((Theory.model_iff _).mp hM _
    (Set.mem_union_right _ ⟨k, φ, hφ, rfl⟩)) p h0 hs y

private lemma s1_lind {k : ℕ} (φ : ls2Lang.Formula (Unit ⊕ Fin k)) (hφ : SingleSorted.IsSigmaB 1 φ)
    (p : Fin k → M) (h0 : φ.Realize (Sum.elim (fun _ => z₀) p))
    (hs : ∀ x : M, φ.Realize (Sum.elim (fun _ => x) p) → φ.Realize (Sum.elim (fun _ => Sₘ x) p))
    (a : M) : φ.Realize (Sum.elim (fun _ => lenₘ a) p) :=
  (realize_lindAxiom φ).mp ((Theory.model_iff _).mp
    (s2Rel_models_lind (R := fun _ => PEmpty) (M := M)) _
    (Set.mem_union_right _ ⟨k, φ, hφ, rfl⟩)) p h0 hs a

private lemma s1_lmax {k : ℕ} (φ : ls2Lang.Formula (Unit ⊕ Fin k)) (hφ : SingleSorted.IsSigmaB 1 φ)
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
    fo_simp [φ, vK, vW, vX, vU, Fin.snoc_last, snoc_zero]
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

private lemma s1_one_smash_half_le {x : M} (hx : x ≠ z₀) : o₀ #ₘ halfₘ x ≤ₘ x := by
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
    fo_simp [φ, vW, vX, vQ, vR, pT, ltRel, Fin.snoc_last, snoc_zero]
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
([CookNguyen2010], §8H.2 Definition 8.108). -/
noncomputable abbrev toTwoSortedL2 (M : Type u) [ls2Lang.Structure M] [M ⊨ s2Theory 1] :
    L2Interp.{u} where
  Num := Log M
  Str := M
  zero := ⟨z₀, z₀, (basic_len_zero (R := fun _ => PEmpty) (M := M) (hM := s1_basic)).symm⟩
  one := ⟨o₀, o₀, (basic_len_one (R := fun _ => PEmpty) (M := M) (hM := s1_basic)).symm⟩
  add x y := ⟨x.val +ₘ y.val, log_add_mem x y⟩
  mul x y := ⟨x.val *ₘ y.val, by exact log_mul_mem (hM := s1_basic) x y⟩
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
  fo_simp [quotDiffFormula, ltRel, Fin.snoc_last, snoc_zero, snoc_one, snoc_two, snoc_three,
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

private lemma ltRel_imp_strLt {A B : M} (hAB : A <ₘ B) : (toTwoSortedL2 M).strLt A B := by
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
([CookNguyen2010], §8H.2 Definition 8.108 and §8H.5 Exercise 8.126). -/
@[expose] noncomputable def toTwoSortedTwoBasic (M : Type u) [ls2Lang.Structure M]
    [M ⊨ s2Theory 1] : TwoBasicModel.{u} where
  toL2Interp := toTwoSortedL2 M
  b1 x h := by
    have _ : M ⊨ basicTheory := s1_basic (M := M)
    exact basic_succ_ne_zero x.val
      (by simpa [toTwoSortedL2, basic_add_one] using congrArg Subtype.val h)
  b2 x y h := by
    have _ : M ⊨ basicTheory := s1_basic (M := M)
    exact Subtype.ext (basic_succ_inj (R := fun _ => PEmpty) (by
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

/-- The underlying `ℒ_A^2`-interpretation of the `2-BASIC` model `toTwoSortedTwoBasic M`
is `toTwoSortedL2 M` ([CookNguyen2010], §8H.2 Definition 8.108 and §8H.5 Exercise 8.126). -/
@[simp, scoped grind =]
theorem toTwoSortedTwoBasic_toL2Interp :
    (toTwoSortedTwoBasic M).toL2Interp = toTwoSortedL2 M := rfl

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
