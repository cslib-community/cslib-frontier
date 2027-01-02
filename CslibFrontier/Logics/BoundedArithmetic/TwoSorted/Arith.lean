/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.StringArith
import Mathlib.Data.Nat.Bitwise

/-!
# Arithmetic and String Library for Two-Sorted `VPV` Models

This module provides a public arithmetic and finite-string library over any model `M : VPVModel`
of Cook and Nguyen's universal two-sorted bounded arithmetic theory `VPV`, extending
`CslibFrontier/Logics/BoundedArithmetic/VPV.lean` and reusing the base order, commutative semiring,
and binary string-arithmetic APIs from
`CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` and
`CslibFrontier/Logics/BoundedArithmetic/TwoSorted/StringArith.lean` via `VPVModel.toV0Model`.

All theorem, definition, and exercise locators for `[CookNguyen2010]` follow the September 3,
2008 author draft numbering (verified against `manual/sources/bounded-arithmetic.md`).

## Main definitions

* `Cslib.Logic.BoundedArithmetic.VPVModel.subTermOf`, `VPVModel.sub`: bounded truncated
  subtraction `x ∸ y` on `M.Num`.
* `Cslib.Logic.BoundedArithmetic.VPVModel.half`, `VPVModel.tri`, `VPVModel.pairNum`,
  `VPVModel.diagNum`, `VPVModel.fstNum`, `VPVModel.sndNum`: halving and bijective Cantor pairing.
* `Cslib.Logic.BoundedArithmetic.VPVModel.emptyStr`, `VPVModel.cutStr`, `VPVModel.revStr`:
  the empty string, prefix truncation, and bounded bit reversal on `M.Str`.
* `Cslib.Logic.BoundedArithmetic.VPVModel.strCarry`, `VPVModel.strAdd`, `VPVModel.oneStr`,
  `VPVModel.strSucc`: carry-lookahead binary addition and string successor ([CookNguyen2010],
  §4C eq. (47), §8C Definition 8.39 and Exercise 8.40).

## Main results

* `Cslib.Logic.BoundedArithmetic.VPVModel.sub_add_cancel`, `VPVModel.sub_sub_cancel`,
  `VPVModel.sub_lt_sub_left`: truncated subtraction cancellation and order reversal.
* `Cslib.Logic.BoundedArithmetic.VPVModel.sigma0B_max`: bounded `Σ₀ᴮ(ℒ_FP)` number maximization.
* `Cslib.Logic.BoundedArithmetic.VPVModel.fstNum_pairNum`, `VPVModel.sndNum_pairNum`,
  `VPVModel.pairNum_fstNum_sndNum`: Cantor pairing bijection on `M.Num`.
* `Cslib.Logic.BoundedArithmetic.VPVModel.emptyStr_strLe`, `VPVModel.strAdd_comm`,
  `VPVModel.strAdd_strLe_strAdd_iff`, `VPVModel.strLe_strSucc_iff`,
  `VPVModel.isStrSucc_iff_eq_strSucc`: addition compatibility and successor characterization for
  `L2Interp.strLe` ([CookNguyen2010], §8C Exercise 8.40).

## References

* [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010] (September 3,
  2008 author draft numbering).
* Edward Lockhart, `https://github.com/cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
  `cc40325c6eb885d36fc476337a7fc609326ccc66`, Apache-2.0): base `VPV` syntax, semantics,
  `VPVModel`, `VPVModel.pd_le`, and `standardVPVModel`.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

universe u

namespace VPVModel

variable (M : VPVModel.{u})

/-! ### 1. Predecessor, Truncated Subtraction, and `Σ₀ᴮ` Maximization -/

/-- `pd(0) = 0` (axiom `B12'`). -/
@[simp, scoped grind =] theorem pd_zero : M.pd M.zero = M.zero := M.b12'

/-- `x ≠ 0 → pd(x) + 1 = x` (axiom `B12''`). -/
@[scoped grind =] theorem add_pd_one {x : M.Num} (hx : x ≠ M.zero) : M.add (M.pd x) M.one = x :=
  M.b12'' x hx

/-- `pd(x + 1) = x`. -/
@[simp, scoped grind =] theorem pd_succ (x : M.Num) : M.pd (M.add x M.one) = x :=
  M.b2 _ _ (M.b12'' (M.add x M.one) (M.b1 x))

private theorem pd_lt_self {x : M.Num} (hx : x ≠ M.zero) : M.lt (M.pd x) x := by
  have hlt : M.lt (M.pd x) (M.add (M.pd x) M.one) := M.toV0Model.lt_succ_self (M.pd x)
  rwa [M.b12'' x hx] at hlt

private theorem minNumVal_lt_of_witness {Δ : List Sort2} (t : L2NumTerm Δ)
    (φ : OpenFormula (.num :: Δ)) (ρ : Env M.Num M.Str Δ) {w : M.Num}
    (hw : M.lt w (t.eval M.toLFPInterp ρ)) (hφ : φ.Realize M.toLFPInterp (ScopedEnv.cons w ρ)) :
    M.lt (M.minNumVal t φ ρ) (t.eval M.toLFPInterp ρ) :=
  M.toV0Model.not_le_iff_lt.mp fun hle =>
    M.minNum_minimal t φ ρ w ((M.b7 _ _ (M.minNum_le t φ ρ) hle).symm ▸ hw) hφ

private def subFormula : OpenFormula [.num, .num, .num] :=
  .or (.and (.leNum (.var (.there (.there .here))) (.var (.there .here)))
        (.eqNum (.add (.var .here) (.var (.there (.there .here)))) (.var (.there .here))))
      (.and (.not (.leNum (.var (.there (.there .here))) (.var (.there .here))))
        (.eqNum (.var .here) .zero))

/-- Syntactic `ℒ_FP` number term computing bounded truncated subtraction `a ∸ b`. -/
def subTermOf {Γ : List Sort2} (a b : LFPNumTerm Γ) : LFPNumTerm Γ :=
  .minNum (.add (.var .here) .one) subFormula (.consNum a (.consNum b .nil))

/-- Bounded truncated subtraction `x ∸ y` on `M.Num`. -/
def sub (x y : M.Num) : M.Num :=
  M.minNumVal (.add (.var .here) .one) subFormula
    (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty))

/-- Evaluating `subTermOf a b` computes `M.sub` of the evaluated arguments. -/
@[simp, scoped grind =]
theorem eval_subTermOf {Γ : List Sort2} (a b : LFPNumTerm Γ) (ρ : Env M.Num M.Str Γ) :
    (subTermOf a b).eval M.toLFPInterp ρ =
      M.sub (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) := by rfl

/-- `y ≤ x → (x ∸ y) + y = x`. -/
@[scoped grind =]
theorem sub_add_cancel {x y : M.Num} (h : M.le y x) : M.add (M.sub x y) y = x := by
  obtain ⟨d, hd⟩ := M.toV0Model.exists_add_eq_of_le h
  have hd_le : M.le d x := hd ▸ M.b8 d y
  have hlt := M.minNumVal_lt_of_witness (.add (.var .here) .one) subFormula
    (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty)) ((M.b11 d x).mp hd_le) (Or.inl ⟨h, hd⟩)
  exact (M.minNum_sat _ _ _ hlt).elim (·.2) fun ⟨hnot, _⟩ => absurd h hnot

/-- `x ≤ y → x ∸ y = 0`. -/
@[scoped grind =] theorem sub_eq_zero_of_le {x y : M.Num} (h : M.le x y) : M.sub x y = M.zero := by
  by_cases hxy : x = y
  · subst hxy
    exact M.toV0Model.add_right_cancel
      ((M.sub_add_cancel (M.toV0Model.le_refl x)).trans (M.toV0Model.zero_add x).symm)
  · exact M.toV0Model.eq_zero_of_le_zero (M.toV0Model.not_lt_iff_le.mp fun hpos =>
      M.minNum_minimal (.add (.var .here) .one) subFormula
        (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty)) M.zero hpos
        (Or.inr ⟨M.toV0Model.not_le_of_lt ⟨h, hxy⟩, rfl⟩))

/-- `x ∸ y ≤ x`. -/
theorem sub_le (x y : M.Num) : M.le (M.sub x y) x := by
  rcases M.b10 y x with hyx | hxy
  · have h := M.b8 (M.sub x y) y
    rwa [M.sub_add_cancel hyx] at h
  · rw [M.sub_eq_zero_of_le hxy]
    exact M.b9 x
scoped grind_pattern sub_le => M.sub x y

/-- `(x + y) ∸ y = x`. -/
@[simp, scoped grind =]
theorem add_sub_cancel_right (x y : M.Num) : M.sub (M.add x y) y = x :=
  M.toV0Model.add_right_cancel (M.sub_add_cancel (M.toV0Model.le_add_left x y))

/-- `(x + y) ∸ x = y`. -/
@[simp, scoped grind =]
theorem add_sub_cancel_left (x y : M.Num) : M.sub (M.add x y) x = y := by
  rw [show M.add x y = M.add y x from M.toV0Model.add_comm x y, M.add_sub_cancel_right]

/-- `x ∸ 0 = x`. -/
@[simp, scoped grind =] theorem sub_zero (x : M.Num) : M.sub x M.zero = x := by
  have h := M.sub_add_cancel (M.b9 x)
  rwa [M.b3] at h

/-- `x ∸ x = 0`. -/
@[simp, scoped grind =] theorem sub_self (x : M.Num) : M.sub x x = M.zero :=
  M.sub_eq_zero_of_le (M.toV0Model.le_refl x)

/-- `x ∸ 1 = pd(x)`. -/
@[simp, scoped grind =] theorem sub_one (x : M.Num) : M.sub x M.one = M.pd x := by
  by_cases hx : x = M.zero
  · rw [hx, M.sub_eq_zero_of_le (M.b9 M.one), M.b12']
  · have h1x : M.le M.one x := by
      rw [← M.b12'' x hx]
      exact M.toV0Model.le_add_left (M.pd x) M.one
    exact M.toV0Model.add_right_cancel ((M.sub_add_cancel h1x).trans (M.b12'' x hx).symm)

/-- `y ≤ x → x ∸ (x ∸ y) = y`. -/
@[scoped grind =]
theorem sub_sub_cancel {x y : M.Num} (h : M.le y x) : M.sub x (M.sub x y) = y := by
  have h1 := M.add_sub_cancel_left (M.sub x y) y
  rwa [M.sub_add_cancel h] at h1

/-- Strict order reversal for subtraction from an upper bound: `x < y → x < z → z ∸ y < z ∸ x`. -/
theorem sub_lt_sub_left {x y z : M.Num} (hxy : M.lt x y) (hxz : M.lt x z) :
    M.lt (M.sub z y) (M.sub z x) := by
  rcases M.b10 y z with hyz | hzy
  · refine M.toV0Model.not_le_iff_lt.mp fun hle => ?_
    have h1 : M.le (M.add (M.sub z x) x) (M.add (M.sub z y) x) :=
      M.toV0Model.add_le_add hle (M.toV0Model.le_refl x)
    rw [M.sub_add_cancel hxz.1] at h1
    have h2 : M.lt (M.add (M.sub z y) x) (M.add (M.sub z y) y) :=
      M.toV0Model.add_lt_add_left hxy (M.sub z y)
    rw [M.sub_add_cancel hyz] at h2
    exact M.toV0Model.not_lt_of_le h1 h2
  · rw [M.sub_eq_zero_of_le hzy]
    refine M.toV0Model.zero_lt_of_ne_zero fun h0 => hxz.2 ?_
    have h1 := M.sub_add_cancel hxz.1
    rw [show M.sub z x = M.zero from h0, show M.add M.zero x = x from M.toV0Model.zero_add x] at h1
    exact h1

/-- `Σ₀ᴮ(ℒ_FP)-MAX` holds in every `VPVModel` ([CookNguyen2010], §5A Definition 5.5 and §8B):
every `Σ₀ᴮ(ℒ_FP)` predicate realized below `y` has a largest witness `≤ y`. -/
theorem sigma0B_max {Δ : List Sort2} (φ : Sigma0BFormula (.num :: Δ))
    (ρ : Env M.Num M.Str Δ) {y z₀ : M.Num} (hz₀ : M.le z₀ y)
    (hφ : φ.Realize M.toLFPInterp (ScopedEnv.cons z₀ ρ)) :
    ∃ x : M.Num, M.le x y ∧ φ.Realize M.toLFPInterp (ScopedEnv.cons x ρ) ∧
      ∀ z : M.Num, M.lt x z → M.le z y → ¬ φ.Realize M.toLFPInterp (ScopedEnv.cons z ρ) := by
  obtain ⟨X, hXlen, hXbit⟩ := M.sigma0B_comp φ ρ (M.add y M.one)
  have hXz₀ : M.bit X z₀ := (hXbit z₀ ((M.b11 z₀ y).mp hz₀)).mpr hφ
  have hlen0 : M.len X ≠ M.zero :=
    fun h0 => M.toV0Model.not_lt_zero z₀ (show M.lt z₀ M.zero from h0 ▸ M.l1 X z₀ hXz₀)
  have hp := M.b12'' (M.len X) hlen0
  have hpd_lt : M.lt (M.pd (M.len X)) (M.len X) := M.pd_lt_self hlen0
  have hpd_y1 : M.lt (M.pd (M.len X)) (M.add y M.one) := M.toV0Model.lt_of_lt_of_le hpd_lt hXlen
  refine ⟨M.pd (M.len X), (M.b11 _ y).mpr hpd_y1,
    (hXbit _ hpd_y1).mp (M.l2 X (M.pd (M.len X)) hp), fun z hxz hzy hφz => ?_⟩
  exact M.toV0Model.not_lt_of_le (hp ▸ M.toV0Model.succ_le_of_lt hxz)
    (M.l1 X z ((hXbit z ((M.b11 z y).mp hzy)).mpr hφz))

/-! ### 2. Halving and Bijective Cantor Pairing on `M.Num` -/

private def halfFormula : OpenFormula [.num, .num] :=
  .leNum (.var (.there .here)) (.add (.add (.var .here) (.var .here)) .one)

private def halfTermOf {Γ : List Sort2} (a : LFPNumTerm Γ) : LFPNumTerm Γ :=
  .minNum (.add (.var .here) .one) halfFormula (.consNum a .nil)

/-- Integer halving `⌊x / 2⌋` on `M.Num`. -/
def half (x : M.Num) : M.Num :=
  M.minNumVal (.add (.var .here) .one) halfFormula (ScopedEnv.cons x ScopedEnv.empty)

/-- Fundamental specification of halving: `2 · half(x) ≤ x ≤ 2 · half(x) + 1`. -/
theorem half_spec (x : M.Num) :
    M.le (M.add (M.half x) (M.half x)) x ∧ M.le x (M.add (M.add (M.half x) (M.half x)) M.one) := by
  let ρx : Env M.Num M.Str [.num] := ScopedEnv.cons x ScopedEnv.empty
  have hlt : M.lt (M.half x) (M.add x M.one) :=
    M.minNumVal_lt_of_witness (.add (.var .here) .one) halfFormula ρx (M.toV0Model.lt_succ_self x)
      (M.le_trans (M.b8 x x) (M.b8 _ M.one))
  refine ⟨?_, M.minNum_sat (.add (.var .here) .one) halfFormula ρx hlt⟩
  by_cases h0 : M.half x = M.zero
  · rw [h0, M.b3]
    exact M.b9 x
  · have hp := M.b12'' (M.half x) h0
    have hplt : M.lt (M.pd (M.half x)) (M.half x) := M.pd_lt_self h0
    have hsucc := M.toV0Model.succ_le_of_lt (M.toV0Model.not_le_iff_lt.mp
      (M.minNum_minimal (.add (.var .here) .one) halfFormula ρx (M.pd (M.half x)) hplt))
    have hEq : M.add (M.add (M.add (M.pd (M.half x)) (M.pd (M.half x))) M.one) M.one =
        M.add (M.half x) (M.half x) := by
      have hp' : M.toV0Model.add (M.pd (M.half x)) M.toV0Model.one = M.half x := hp
      change M.toV0Model.add (M.toV0Model.add (M.toV0Model.add (M.pd (M.half x)) (M.pd (M.half x)))
        M.toV0Model.one) M.toV0Model.one = M.toV0Model.add (M.half x) (M.half x)
      rw [M.toV0Model.add_assoc (M.pd (M.half x)) (M.pd (M.half x)) M.toV0Model.one, hp',
        M.toV0Model.add_comm (M.pd (M.half x)), ← M.toV0Model.b4, hp']
    exact hEq ▸ hsucc

/-- `half(x) ≤ x`. -/
theorem half_le (x : M.Num) : M.le (M.half x) x :=
  M.le_trans (M.b8 (M.half x) (M.half x)) (M.half_spec x).1
scoped grind_pattern half_le => M.half x

/-- Uniqueness characterization of `half`: if `2k ≤ x ≤ 2k + 1` then `half(x) = k`. -/
theorem half_eq_of_bounds {x k : M.Num}
    (hlo : M.le (M.add k k) x) (hhi : M.le x (M.add (M.add k k) M.one)) : M.half x = k := by
  refine M.b7 _ _ (M.toV0Model.not_lt_iff_le.mp fun hlt => M.minNum_minimal (.add (.var .here) .one)
      halfFormula (ScopedEnv.cons x ScopedEnv.empty) k hlt hhi)
    (M.toV0Model.not_lt_iff_le.mp fun hlt => ?_)
  have h2 := M.toV0Model.add_le_add (M.toV0Model.succ_le_of_lt hlt) (M.toV0Model.succ_le_of_lt hlt)
  rw [M.toV0Model.b4, M.toV0Model.succ_add] at h2
  exact M.toV0Model.not_lt_of_le (M.half_spec x).2
    (M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self _) h2) hlo)

/-- `half(x + x) = x`. -/
@[simp, scoped grind =] theorem half_double (x : M.Num) : M.half (M.add x x) = x :=
  M.half_eq_of_bounds (M.toV0Model.le_refl _) (M.b8 _ M.one)

/-- `half(x + x + 1) = x`. -/
@[simp, scoped grind =] theorem half_double_succ (x : M.Num) :
    M.half (M.add (M.add x x) M.one) = x :=
  M.half_eq_of_bounds (M.b8 _ M.one) (M.toV0Model.le_refl _)

private def triTermOf {Γ : List Sort2} (a : LFPNumTerm Γ) : LFPNumTerm Γ :=
  halfTermOf (.mul a (.add a .one))

/-- Triangular number `tri(s) = ⌊s(s + 1) / 2⌋` on `M.Num`. -/
def tri (s : M.Num) : M.Num := M.half (M.mul s (M.add s M.one))

/-- `tri(0) = 0`. -/
@[simp, scoped grind =] theorem tri_zero : M.tri M.zero = M.zero := by
  unfold tri
  rw [show M.mul M.zero (M.add M.zero M.one) = M.zero from M.toV0Model.zero_mul _]
  exact M.toV0Model.eq_zero_of_le_zero (M.half_le M.zero)

private theorem tri_step_prod (k : M.Num)
    (ih : M.add (M.tri k) (M.tri k) = M.mul k (M.add k M.one)) :
    M.mul (M.add k M.one) (M.add (M.add k M.one) M.one) =
      M.add (M.add (M.tri k) (M.add k M.one)) (M.add (M.tri k) (M.add k M.one)) := by
  have ih' : M.toV0Model.add (M.tri k) (M.tri k) =
      M.toV0Model.mul k (M.toV0Model.add k M.toV0Model.one) := ih
  change M.toV0Model.mul (M.toV0Model.add k M.toV0Model.one)
      (M.toV0Model.add (M.toV0Model.add k M.toV0Model.one) M.toV0Model.one) =
    M.toV0Model.add (M.toV0Model.add (M.tri k) (M.toV0Model.add k M.toV0Model.one))
      (M.toV0Model.add (M.tri k) (M.toV0Model.add k M.toV0Model.one))
  rw [M.toV0Model.b6, M.toV0Model.succ_mul, ← ih',
    M.toV0Model.add_assoc (M.tri k) (M.tri k) (M.toV0Model.add k M.toV0Model.one),
    M.toV0Model.add_comm (M.tri k) (M.toV0Model.add k M.toV0Model.one),
    ← M.toV0Model.add_assoc (M.tri k) (M.toV0Model.add k M.toV0Model.one) (M.tri k),
    M.toV0Model.add_assoc (M.toV0Model.add (M.tri k) (M.toV0Model.add k M.toV0Model.one)),
    M.toV0Model.add_comm (M.toV0Model.add k M.toV0Model.one) (M.tri k)]

/-- `2 · tri(s) = s · (s + 1)` in every `VPVModel`. -/
theorem double_tri (s : M.Num) : M.add (M.tri s) (M.tri s) = M.mul s (M.add s M.one) := by
  let φ : OpenFormula [.num] :=
    .eqNum (.add (triTermOf (.var .here)) (triTermOf (.var .here)))
      (.mul (.var .here) (.add (.var .here) .one))
  have hφ : ∀ k : M.Num, φ.Realize M.toLFPInterp (ScopedEnv.cons k ScopedEnv.empty) ↔
      M.add (M.tri k) (M.tri k) = M.mul k (M.add k M.one) := fun _ => Iff.rfl
  refine (hφ s).mp (M.open_ind φ ScopedEnv.empty
    ((hφ M.zero).mpr (by
      rw [M.tri_zero, M.b3, show M.mul M.zero _ = M.zero from M.toV0Model.zero_mul _]))
    (fun k ih => by
      have hprod := M.tri_step_prod k ((hφ k).mp ih)
      have htri : M.tri (M.add k M.one) = M.add (M.tri k) (M.add k M.one) := by
        change M.half (M.mul (M.add k M.one) (M.add (M.add k M.one) M.one)) = _
        rw [hprod, M.half_double]
      exact (hφ (M.add k M.one)).mpr (by rw [htri, hprod])) s)

/-- Recurrence `tri(s + 1) = tri(s) + (s + 1)`. -/
theorem tri_succ (s : M.Num) : M.tri (M.add s M.one) = M.add (M.tri s) (M.add s M.one) := by
  change M.half (M.mul (M.add s M.one) (M.add (M.add s M.one) M.one)) = _
  rw [M.tri_step_prod s (M.double_tri s), M.half_double]

/-- `tri` is monotone: `a ≤ b → tri(a) ≤ tri(b)`. -/
theorem tri_mono {a b : M.Num} (h : M.le a b) : M.le (M.tri a) (M.tri b) := by
  refine M.toV0Model.not_lt_iff_le.mp fun hlt => ?_
  have h2 : M.lt (M.add (M.tri b) (M.tri b)) (M.add (M.tri a) (M.tri a)) :=
    M.toV0Model.lt_trans (M.toV0Model.add_lt_add_right hlt (M.tri b))
      (M.toV0Model.add_lt_add_left hlt (M.tri a))
  rw [M.double_tri, M.double_tri] at h2
  exact M.toV0Model.not_lt_of_le
    (M.toV0Model.mul_le_mul h (M.toV0Model.add_le_add h (M.toV0Model.le_refl M.one))) h2

/-- Cantor pairing function `⟨x, y⟩ = tri(x + y) + y` on `M.Num`. -/
def pairNum (x y : M.Num) : M.Num := M.add (M.tri (M.add x y)) y

private def diagFormula : OpenFormula [.num, .num] :=
  .not (.leNum (triTermOf (.add (.var .here) .one)) (.var (.there .here)))

/-- Diagonal index `diagNum(p)`: the unique `s` with `tri(s) ≤ p < tri(s + 1)`. -/
def diagNum (p : M.Num) : M.Num :=
  M.minNumVal (.add (.var .here) .one) diagFormula (ScopedEnv.cons p ScopedEnv.empty)

/-- Second projection `sndNum(p) = p ∸ tri(diagNum(p))` of Cantor pairing. -/
def sndNum (p : M.Num) : M.Num := M.sub p (M.tri (M.diagNum p))

/-- First projection `fstNum(p) = diagNum(p) ∸ sndNum(p)` of Cantor pairing. -/
def fstNum (p : M.Num) : M.Num := M.sub (M.diagNum p) (M.sndNum p)

/-- Specification of `diagNum(p)`: `tri(diagNum(p)) ≤ p < tri(diagNum(p) + 1)`. -/
theorem diagNum_spec (p : M.Num) :
    M.le (M.tri (M.diagNum p)) p ∧ M.lt p (M.tri (M.add (M.diagNum p) M.one)) := by
  let ρp : Env M.Num M.Str [.num] := ScopedEnv.cons p ScopedEnv.empty
  have hreal : ∀ z : M.Num, diagFormula.Realize M.toLFPInterp (ScopedEnv.cons z ρp) ↔
      ¬ M.le (M.tri (M.add z M.one)) p := fun _ => Iff.rfl
  have hp_lt : M.lt p (M.tri (M.add p M.one)) := by
    rw [M.tri_succ]
    exact M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self p)
      (M.toV0Model.le_add_left (M.tri p) (M.add p M.one))
  have hlt := M.minNumVal_lt_of_witness (.add (.var .here) .one) diagFormula ρp
    (M.toV0Model.lt_succ_self p) ((hreal p).mpr (M.toV0Model.not_le_of_lt hp_lt))
  refine ⟨?_, M.toV0Model.not_le_iff_lt.mp ((hreal (M.diagNum p)).mp (M.minNum_sat _ _ _ hlt))⟩
  by_cases h0 : M.diagNum p = M.zero
  · rw [h0, M.tri_zero]
    exact M.b9 p
  · have hp := M.b12'' (M.diagNum p) h0
    have hplt : M.lt (M.pd (M.diagNum p)) (M.diagNum p) := M.pd_lt_self h0
    have hnot := M.minNum_minimal (.add (.var .here) .one) diagFormula ρp _ hplt
    rw [hreal, hp] at hnot
    exact Classical.not_not.mp hnot

/-- `diagNum(pairNum x y) = x + y`. -/
@[simp, scoped grind =]
theorem diagNum_pairNum (x y : M.Num) : M.diagNum (M.pairNum x y) = M.add x y := by
  let s := M.add x y
  let p := M.pairNum x y
  have hhi : M.lt p (M.tri (M.add s M.one)) := by
    rw [M.tri_succ]
    exact M.toV0Model.lt_of_le_of_lt
      (M.toV0Model.add_le_add (M.toV0Model.le_refl _) (M.toV0Model.le_add_left x y))
      (M.toV0Model.add_lt_add_left (M.toV0Model.lt_succ_self s) (M.tri s))
  obtain ⟨hdlo, hdhi⟩ := M.diagNum_spec p
  exact M.b7 _ _
    (M.toV0Model.not_lt_iff_le.mp fun hlt =>
      M.toV0Model.not_lt_of_le (M.le_trans (M.tri_mono (M.toV0Model.succ_le_of_lt hlt)) hdlo) hhi)
    (M.toV0Model.not_lt_iff_le.mp fun hlt =>
      M.toV0Model.not_lt_of_le
        (M.le_trans (M.tri_mono (M.toV0Model.succ_le_of_lt hlt)) (M.b8 _ y)) hdhi)

/-- Second projection recovers `y` from `pairNum x y`. -/
@[simp, scoped grind =]
theorem sndNum_pairNum (x y : M.Num) : M.sndNum (M.pairNum x y) = y := by
  unfold sndNum
  rw [M.diagNum_pairNum]
  exact M.add_sub_cancel_left (M.tri (M.add x y)) y

/-- First projection recovers `x` from `pairNum x y`. -/
@[simp, scoped grind =]
theorem fstNum_pairNum (x y : M.Num) : M.fstNum (M.pairNum x y) = x := by
  unfold fstNum
  rw [M.diagNum_pairNum, M.sndNum_pairNum]
  exact M.add_sub_cancel_right x y

/-- Cantor pairing is surjective: `pairNum (fstNum p) (sndNum p) = p`. -/
@[simp, scoped grind =]
theorem pairNum_fstNum_sndNum (p : M.Num) : M.pairNum (M.fstNum p) (M.sndNum p) = p := by
  obtain ⟨hlo, hhi⟩ := M.diagNum_spec p
  have hsum : M.add (M.tri (M.diagNum p)) (M.sndNum p) = p :=
    (M.toV0Model.add_comm _ _).trans (M.sub_add_cancel hlo)
  have hsnd_le : M.le (M.sndNum p) (M.diagNum p) := by
    rw [M.tri_succ] at hhi
    have hhi' : M.lt (M.add (M.tri (M.diagNum p)) (M.sndNum p))
        (M.add (M.tri (M.diagNum p)) (M.add (M.diagNum p) M.one)) := by
      rwa [hsum]
    exact M.toV0Model.le_of_lt_succ (M.toV0Model.not_le_iff_lt.mp fun hle =>
      M.toV0Model.not_lt_of_le (M.toV0Model.add_le_add (M.toV0Model.le_refl _) hle) hhi')
  unfold pairNum fstNum
  rwa [M.sub_add_cancel hsnd_le]

/-- `x ≤ pairNum x y`. -/
theorem le_pairNum_left (x y : M.Num) : M.le x (M.pairNum x y) := by
  have hs : M.le (M.add x y) (M.tri (M.add x y)) := by
    by_cases h0 : M.add x y = M.zero
    · rw [h0, M.tri_zero]
      exact M.toV0Model.le_refl M.zero
    · rw [← M.b12'' (M.add x y) h0, M.tri_succ]
      exact M.toV0Model.le_add_left _ _
  exact M.le_trans (M.b8 x y) (M.le_trans hs (M.b8 _ y))
scoped grind_pattern le_pairNum_left => M.pairNum x y

/-- `y ≤ pairNum x y`. -/
theorem le_pairNum_right (x y : M.Num) : M.le y (M.pairNum x y) := M.toV0Model.le_add_left _ y
scoped grind_pattern le_pairNum_right => M.pairNum x y

/-- `fstNum p ≤ p`. -/
theorem fstNum_le (p : M.Num) : M.le (M.fstNum p) p := by
  have h := M.le_pairNum_left (M.fstNum p) (M.sndNum p)
  rwa [M.pairNum_fstNum_sndNum p] at h
scoped grind_pattern fstNum_le => M.fstNum p

/-- `sndNum p ≤ p`. -/
theorem sndNum_le (p : M.Num) : M.le (M.sndNum p) p := M.sub_le p _
scoped grind_pattern sndNum_le => M.sndNum p

/-! ### 3. Empty String, Prefix Truncation (`cutStr`), and String Reversal (`revStr`) -/

/-- The unique empty string `∅` of length `0` in `M.Str`. -/
noncomputable def emptyStr : M.Str := M.toV0Model.emptyStr

/-- No bit is set in `emptyStr`. -/
@[simp] theorem emptyStr_bit (z : M.Num) : ¬ M.bit M.emptyStr z := M.toV0Model.emptyStr_bit z

/-- The empty string has length `0`. -/
@[simp, scoped grind =] theorem len_emptyStr : M.len M.emptyStr = M.zero :=
  M.toV0Model.emptyStr_len

/-- A string is `emptyStr` iff its length is `0`. -/
theorem eq_emptyStr_iff_len_eq_zero {X : M.Str} : X = M.emptyStr ↔ M.len X = M.zero :=
  M.toV0Model.eq_emptyStr_iff

/-- The empty string is least under `strLe` ([CookNguyen2010], §8C Exercise 8.40(c)). -/
@[simp] theorem emptyStr_strLe (X : M.Str) : M.toL2Interp.strLe M.emptyStr X :=
  M.toV0Model.emptyStr_strLe X

/-- Prefix truncation `cutStr X b` keeping bits of `X` strictly below `b`. -/
noncomputable def cutStr (X : M.Str) (b : M.Num) : M.Str := M.toV0Model.cutStr X b

/-- Bit specification of prefix truncation: `(cutStr X b)(z) ↔ z < b ∧ X(z)`. -/
@[simp, scoped grind =]
theorem cutStr_bit (X : M.Str) (b z : M.Num) : M.bit (M.cutStr X b) z ↔ M.lt z b ∧ M.bit X z :=
  M.toV0Model.cutStr_bit X b z

/-- `|cutStr X b| ≤ b`. -/
theorem cutStr_len_le (X : M.Str) (b : M.Num) : M.le (M.len (M.cutStr X b)) b :=
  M.toV0Model.cutStr_len_le X b
scoped grind_pattern cutStr_len_le => M.len (M.cutStr X b)

/-- `|cutStr X b| ≤ |X|`. -/
theorem cutStr_len_le_len (X : M.Str) (b : M.Num) : M.le (M.len (M.cutStr X b)) (M.len X) :=
  M.toV0Model.cutStr_len_le_len X b
scoped grind_pattern cutStr_len_le_len => M.len (M.cutStr X b)

/-- Truncating above `|X|` leaves `X` unchanged. -/
@[scoped grind =] theorem cutStr_of_len_le {X : M.Str} {b : M.Num} (h : M.le (M.len X) b) :
    M.cutStr X b = X := M.toV0Model.cutStr_of_len_le h

/-- Truncating to length `0` yields `emptyStr`. -/
@[simp, scoped grind =]
theorem cutStr_zero (X : M.Str) : M.cutStr X M.zero = M.emptyStr := M.toV0Model.cutStr_zero X

/-- Nested prefix truncation `cutStr (cutStr X a) b = cutStr X b` when `b ≤ a`. -/
@[scoped grind =] theorem cutStr_cutStr_of_le (X : M.Str) {a b : M.Num} (h : M.le b a) :
    M.cutStr (M.cutStr X a) b = M.cutStr X b := M.toV0Model.cutStr_cutStr_of_le X h

private def revFormula : OpenFormula [.num, .str, .num] :=
  .bit (.svar (.there .here)) (subTermOf (.pd (.var (.there (.there .here)))) (.var .here))

/-- Bounded bit reversal `revStr X b` reversing the bit window `[0, b)` of `X`
([CookNguyen2010], §8C.2 proof of Theorem 8.52). -/
def revStr (X : M.Str) (b : M.Num) : M.Str :=
  M.compStrVal (.var (.there .here)) revFormula
    (ScopedEnv.cons X (ScopedEnv.cons b ScopedEnv.empty))

/-- Bit specification of bounded string reversal: `(revStr X b)(z) ↔ z < b ∧ X(pd(b) ∸ z)`. -/
@[simp, scoped grind =]
theorem revStr_bit (X : M.Str) (b z : M.Num) :
    M.bit (M.revStr X b) z ↔ M.lt z b ∧ M.bit X (M.sub (M.pd b) z) :=
  M.compStr_bit _ _ _ z

/-- `|revStr X b| ≤ b`. -/
theorem revStr_len_le (X : M.Str) (b : M.Num) : M.le (M.len (M.revStr X b)) b :=
  M.compStr_len_le _ _ _
scoped grind_pattern revStr_len_le => M.len (M.revStr X b)

/-- Reversing twice over window `b` recovers the prefix truncation `cutStr X b`. -/
@[simp, scoped grind =]
theorem revStr_revStr (X : M.Str) (b : M.Num) : M.revStr (M.revStr X b) b = M.cutStr X b := by
  have haux : ∀ {z}, M.lt z b → M.le z (M.pd b) ∧ M.lt (M.pd b) b := fun {z} hzb => by
    have hb0 : b ≠ M.zero := fun h => M.toV0Model.not_lt_zero z (show M.lt z M.zero from h ▸ hzb)
    have hbp := M.b12'' b hb0
    exact ⟨(M.b11 z (M.pd b)).mpr (hbp.symm ▸ hzb), M.pd_lt_self hb0⟩
  refine M.str_ext fun z => ?_
  rw [M.revStr_bit, M.revStr_bit, M.cutStr_bit]
  exact ⟨fun ⟨hzb, _, hX⟩ => ⟨hzb, by rwa [M.sub_sub_cancel (haux hzb).1] at hX⟩,
    fun ⟨hzb, hX⟩ => ⟨hzb, M.toV0Model.lt_of_le_of_lt (M.sub_le (M.pd b) z) (haux hzb).2,
      by rwa [M.sub_sub_cancel (haux hzb).1]⟩⟩

/-! ### 4. Carry-Lookahead Binary Addition (`strAdd`) and String Successor (`strSucc`) -/

/-- Carry-lookahead predicate `strCarry X Y i`: whether binary addition of `X` and `Y`
produces a carry into bit position `i` ([CookNguyen2010], §4C eq. (47)). -/
def strCarry (X Y : M.Str) (i : M.Num) : Prop := M.toL2Interp.strCarry X Y i

/-- Unfolding characterization of `strCarry`. -/
theorem strCarry_iff {X Y : M.Str} {i : M.Num} : M.strCarry X Y i ↔
    ∃ j : M.Num, M.lt j i ∧ M.bit X j ∧ M.bit Y j ∧
      ∀ k : M.Num, M.lt j k → M.lt k i → M.bit X k ∨ M.bit Y k := Iff.rfl

/-- There is no carry into bit position `0`. -/
@[simp] theorem strCarry_zero (X Y : M.Str) : ¬ M.strCarry X Y M.zero :=
  M.toV0Model.strCarry_zero X Y

/-- Recurrence for binary addition carries into `i + 1`. -/
theorem strCarry_succ_iff (X Y : M.Str) (i : M.Num) :
    M.strCarry X Y (M.add i M.one) ↔
      (M.bit X i ∧ M.bit Y i) ∨ ((M.bit X i ∨ M.bit Y i) ∧ M.strCarry X Y i) :=
  M.toV0Model.strCarry_succ_iff X Y i

/-- Symmetry of carry bits: `strCarry X Y i ↔ strCarry Y X i`. -/
theorem strCarry_comm (X Y : M.Str) (i : M.Num) : M.strCarry X Y i ↔ M.strCarry Y X i :=
  M.toL2Interp.strCarry_comm X Y i

/-- Carry-lookahead binary string addition `strAdd X Y` on `M.Str`
([CookNguyen2010], §4C eq. (47) and §8C Exercise 8.40). -/
noncomputable def strAdd (X Y : M.Str) : M.Str := M.toV0Model.strAdd X Y

/-- Bit specification of binary string addition `strAdd X Y`. -/
theorem strAdd_bit (X Y : M.Str) (i : M.Num) :
    M.bit (M.strAdd X Y) i ↔ ((M.bit X i ↔ ¬ M.bit Y i) ↔ ¬ M.strCarry X Y i) :=
  M.toV0Model.strAdd_bit X Y i

/-- `|strAdd X Y| ≤ |X| + |Y| + 1`. -/
theorem strAdd_len_le (X Y : M.Str) :
    M.le (M.len (M.strAdd X Y)) (M.add (M.add (M.len X) (M.len Y)) M.one) :=
  M.toV0Model.strAdd_len_le X Y
scoped grind_pattern strAdd_len_le => M.len (M.strAdd X Y)

/-- Commutativity of binary string addition. -/
theorem strAdd_comm (X Y : M.Str) : M.strAdd X Y = M.strAdd Y X := M.toV0Model.strAdd_comm X Y

/-- Adding the empty string on the right is the identity. -/
@[simp, scoped grind =] theorem strAdd_empty (X : M.Str) : M.strAdd X M.emptyStr = X :=
  M.toV0Model.strAdd_empty X

/-- Adding the empty string on the left is the identity. -/
@[simp, scoped grind =] theorem empty_strAdd (X : M.Str) : M.strAdd M.emptyStr X = X :=
  M.toV0Model.empty_strAdd X

/-- The singleton-bit string `{0}` representing `1` in binary. -/
noncomputable def oneStr : M.Str := M.toV0Model.oneStr

/-- Bit specification of `oneStr`: `oneStr(i) ↔ i = 0`. -/
@[simp, scoped grind =]
theorem oneStr_bit (i : M.Num) : M.bit M.oneStr i ↔ i = M.zero := M.toV0Model.oneStr_bit i

/-- Binary string successor `strSucc X = X + 1`. -/
noncomputable def strSucc (X : M.Str) : M.Str := M.toV0Model.strSucc X

/-- Strict addition compatibility of `strLt` on the right: `X < Y → X + Z < Y + Z`. -/
theorem strAdd_strLt_strAdd_right {X Y : M.Str} (h : M.toL2Interp.strLt X Y) (Z : M.Str) :
    M.toL2Interp.strLt (M.strAdd X Z) (M.strAdd Y Z) :=
  M.toV0Model.strAdd_strLt_strAdd_right h Z

/-- Bidirectional addition compatibility of `strLe`: `X ≤ Y ↔ X + Z ≤ Y + Z`
([CookNguyen2010], §8C Exercise 8.40(d)). -/
theorem strAdd_strLe_strAdd_iff (X Y Z : M.Str) :
    M.toL2Interp.strLe (M.strAdd X Z) (M.strAdd Y Z) ↔ M.toL2Interp.strLe X Y :=
  M.toV0Model.strAdd_strLe_strAdd_iff X Y Z

/-- `X ≤ X + Y` for binary string addition. -/
theorem strLe_strAdd_right (X Y : M.Str) : M.toL2Interp.strLe X (M.strAdd X Y) :=
  M.toV0Model.strLe_strAdd_right X Y
scoped grind_pattern strLe_strAdd_right => M.strAdd X Y

/-- `X < strSucc X`. -/
theorem strLt_strSucc (X : M.Str) : M.toL2Interp.strLt X (M.strSucc X) :=
  M.toV0Model.strLt_strSucc X
scoped grind_pattern strLt_strSucc => M.strSucc X

/-- No string lies strictly between `X` and `strSucc X`: `strSucc X ≤ Z ↔ X < Z`. -/
theorem strLe_strSucc_iff {X Z : M.Str} :
    M.toL2Interp.strLe (M.strSucc X) Z ↔ M.toL2Interp.strLt X Z := M.toV0Model.strLe_strSucc_iff

/-- In a `VPVModel`, `IsStrSucc X Y` holds iff `Y = M.strSucc X`. -/
theorem isStrSucc_iff_eq_strSucc {X Y : M.Str} :
    M.toL2Interp.IsStrSucc X Y ↔ Y = M.strSucc X := M.toV0Model.isStrSucc_iff_eq_strSucc

end VPVModel

/-! ### 5. Standard Model Correspondence and Non-Vacuity Witnesses -/

/-- On `standardVPVModel`, `sub` coincides with `Nat.sub`. -/
theorem standardVPVModel_sub (x y : ℕ) : (standardVPVModel.sub x y : ℕ) = x - y := by
  let d : ℕ := standardVPVModel.sub x y
  change d = x - y
  by_cases h : y ≤ x
  · have hsum : d + y = x := standardVPVModel.sub_add_cancel (x := x) (y := y) h
    omega
  · have hz : d = 0 := standardVPVModel.sub_eq_zero_of_le (x := x) (y := y) (Nat.le_of_not_ge h)
    omega

private theorem nat_lt_of_std_strLt {a b : ℕ}
    (h : standardVPVModel.toL2Interp.strLt a b) : a < b := by
  rcases h with ⟨(m : ℕ), hna, hb, hhi⟩
  have hdiv : a / 2 ^ (m + 1) = b / 2 ^ (m + 1) := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have heq : a.testBit (i + (m + 1)) = true ↔ b.testBit (i + (m + 1)) = true :=
      hhi (i + (m + 1)) (show m ≤ i + (m + 1) ∧ m ≠ i + (m + 1) by omega)
    cases ha' : a.testBit (i + (m + 1)) <;> cases hb' : b.testBit (i + (m + 1)) <;> simp_all
  have hbitA : (a / 2 ^ m) % 2 = 0 := by
    have ha0 : a.testBit m = false := Bool.eq_false_iff.mpr hna
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using ha0
  have hbitB : (b / 2 ^ m) % 2 = 1 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using
      (show b.testBit m = true from hb)
  have h1 : a / 2 ^ m / 2 = b / 2 ^ m / 2 := by
    simpa [Nat.div_div_eq_div_mul, Nat.pow_succ] using hdiv
  have hstep : (a / 2 ^ m + 1) * 2 ^ m ≤ (b / 2 ^ m) * 2 ^ m :=
    Nat.mul_le_mul_right _ (by omega)
  have hdm := Nat.div_add_mod a (2 ^ m)
  have hml := Nat.mod_lt a (Nat.two_pow_pos m)
  have hb_ge := Nat.div_mul_le_self b (2 ^ m)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ m)] at *
  omega

/-- On `standardVPVModel`, `L2Interp.strLe` coincides with the standard order `≤` on `ℕ`. -/
theorem standardVPVModel_strLe_iff (X Y : ℕ) :
    standardVPVModel.toL2Interp.strLe X Y ↔ X ≤ Y := by
  have hlt_iff : standardVPVModel.toL2Interp.strLt X Y ↔ X < Y :=
    ⟨nat_lt_of_std_strLt, fun hXY => by
      rcases standardVPVModel.toV0Model.strLt_trichotomy X Y with rfl | hlt | hgt
      · omega
      · exact hlt
      · exact absurd (nat_lt_of_std_strLt hgt) (by omega)⟩
  change (X = Y ∨ standardVPVModel.toL2Interp.strLt X Y) ↔ X ≤ Y
  rw [hlt_iff]
  omega

-- Concrete non-vacuity and boundary witnesses (not listed under Main results).
private example : (standardVPVModel.sub (2 : ℕ) (5 : ℕ) : ℕ) = (0 : ℕ) :=
  standardVPVModel_sub 2 5

private example : (standardVPVModel.fstNum (standardVPVModel.pairNum (3 : ℕ) (7 : ℕ)) : ℕ) =
    (3 : ℕ) ∧ (standardVPVModel.sndNum (standardVPVModel.pairNum (3 : ℕ) (7 : ℕ)) : ℕ) = (7 : ℕ) :=
  ⟨standardVPVModel.fstNum_pairNum (3 : ℕ) (7 : ℕ), standardVPVModel.sndNum_pairNum (3 : ℕ) (7 : ℕ)⟩

private example : standardVPVModel.toL2Interp.strLe (3 : ℕ) (5 : ℕ) ∧
    ¬ standardVPVModel.toL2Interp.strLe (5 : ℕ) (3 : ℕ) := by
  rw [standardVPVModel_strLe_iff, standardVPVModel_strLe_iff]
  omega

end Cslib.Logic.BoundedArithmetic
