/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Models

/-!
# Binary-String Arithmetic in Two-Sorted `V^i` Models

This module provides the shared binary-string arithmetic library over arbitrary `ℒ_A^2`
interpretations (`L2Interp`) and two-sorted bounded comprehension models (`ViModel r`): the
carry-lookahead predicate (`L2Interp.strCarry`) and its `Σ₀ᴮ` defining formula (`strCarryF`),
the empty string (`ViModel.emptyStr`), singleton bit string (`ViModel.oneStr`), prefix truncation
(`ViModel.cutStr`), carry-lookahead binary addition (`ViModel.strAdd`, `strAddEqF`),
borrow-lookahead binary subtraction (`ViModel.strSub`), and binary string successor
(`ViModel.strSucc`), together with commutative monoid, strict order compatibility, and immediate
successor characterization laws ([CookNguyen2010], §4C eq. (47) and §8C Definition 8.39 /
Exercise 8.40).

Both `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Arith.lean` (via `VPVModel.toV0Model`) and
`CslibFrontier/Logics/BoundedArithmetic/RSUV/FlatArith.lean` reuse this module directly.

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.L2Interp.strCarry`, `strCarryF`: carry-lookahead predicate on
  any `L2Interp` and its `Σ₀ᴮ` defining formula ([CookNguyen2010], §4C eq. (47)).
* `Cslib.Logic.BoundedArithmetic.ViModel.emptyStr`, `ViModel.oneStr`, `ViModel.cutStr`: empty
  string, singleton unit string `{0}`, and prefix truncation in any `V^r` model.
* `Cslib.Logic.BoundedArithmetic.ViModel.strAdd`, `strAddEqF`, `ViModel.strSub`,
  `ViModel.strSucc`: carry-lookahead binary addition, borrow-lookahead binary subtraction, and
  binary string successor on `N.Str` ([CookNguyen2010], §4C eq. (47), §8C Exercise 8.40).

## Main results

* `Cslib.Logic.BoundedArithmetic.L2Interp.realize_strCarryF`, `L2Interp.strCarry_comm`,
  `TwoBasicModel.strCarry_zero`, `ViModel.strCarry_succ_iff`: carry-lookahead specification and
  recurrence laws.
* `Cslib.Logic.BoundedArithmetic.ViModel.strAdd_comm`, `ViModel.strAdd_assoc`,
  `ViModel.strSub_add_cancel`: commutative monoid and subtraction cancellation laws for `strAdd`.
* `Cslib.Logic.BoundedArithmetic.ViModel.strAdd_strLt_strAdd_right`,
  `ViModel.strAdd_strLe_strAdd_iff`, `ViModel.strLe_strSucc_iff`,
  `ViModel.isStrSucc_iff_eq_strSucc`: strict/weak order compatibility and successor
  characterization for `L2Interp.strLe` ([CookNguyen2010], §8C Exercise 8.40).

## References

* [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010] (September 3,
  2008 author draft), §4C eq. (47) and §8C Definition 8.39 / Exercise 8.40.
* Direct repository foundations adapted and generalized from `VPVModel` to `L2Interp` / `ViModel`
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0):
  - Edward Lockhart: `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`
    (commit `aae92eda7e6abbb9c14209be41845f4b5377d89f`).
  - Edward Lockhart and Samuel Schlesinger:
    `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` and
    `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Arith.lean`
    (commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`): `VPVModel.emptyStr`, `VPVModel.cutStr`,
    `VPVModel.oneStr`, `VPVModel.strCarry`, `VPVModel.strAdd`, `VPVModel.strSucc`, and
    carry-lookahead addition laws generalized here to arbitrary `ViModel r` and `L2Interp`.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

universe u

/-! ### 1. Carry-Lookahead Predicate on `L2Interp` and `TwoBasicModel` -/

/-- `Σ₀ᴮ` formula for carry-lookahead `Carry(X, Y, i)` in context `Γ`
([CookNguyen2010], §4C eq. (47)). -/
@[expose] def strCarryF {Γ : List Sort2} (vi : L2NumTerm Γ) (vX vY : ScopedVar Γ .str) :
    BoundedFormula2 Γ :=
  .bExNum vi (.and (.and (.bit (.there vX) (.var .here)) (.bit (.there vY) (.var .here)))
    (.bAllNum (vi.ren .there) (.imp (.ltNum (.var (.there .here)) (.var .here))
      (.or (.bit (.there (.there vX)) (.var .here)) (.bit (.there (.there vY)) (.var .here))))))

namespace L2Interp

variable (I : L2Interp.{u})

/-- Carry-lookahead predicate `I.strCarry X Y i`: whether binary addition of `X` and `Y`
produces a carry into bit position `i` ([CookNguyen2010], §4C eq. (47)). -/
@[expose] def strCarry (X Y : I.Str) (i : I.Num) : Prop :=
  ∃ j : I.Num, I.lt j i ∧ I.bit X j ∧ I.bit Y j ∧
    ∀ k : I.Num, I.lt j k → I.lt k i → I.bit X k ∨ I.bit Y k

/-- Realization of `strCarryF` coincides with `I.strCarry`. -/
theorem realize_strCarryF {Γ : List Sort2} (vi : L2NumTerm Γ) (vX vY : ScopedVar Γ .str)
    (ρ : Env I.Num I.Str Γ) :
    (strCarryF vi vX vY).Realize I ρ ↔ I.strCarry (ρ vX) (ρ vY) (vi.eval2 I ρ) := by
  simp only [strCarryF, strCarry, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, L2NumTerm.eval2_ren_num1]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun k hjk hki => h3 k hki hjk⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun k hki hjk => h3 k hjk hki⟩⟩

/-- Symmetry of carry bits: `I.strCarry X Y i ↔ I.strCarry Y X i`. -/
theorem strCarry_comm (X Y : I.Str) (i : I.Num) : I.strCarry X Y i ↔ I.strCarry Y X i := by
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact ⟨fun ⟨hX, hY, hp⟩ => ⟨hY, hX, fun k h1 h2 => (hp k h1 h2).symm⟩,
    fun ⟨hY, hX, hp⟩ => ⟨hX, hY, fun k h1 h2 => (hp k h1 h2).symm⟩⟩

end L2Interp

/-- There is no carry into bit position `0` in any `TwoBasicModel`. -/
@[simp] theorem TwoBasicModel.strCarry_zero (M : TwoBasicModel.{u}) (X Y : M.Str) :
    ¬ M.strCarry X Y M.zero :=
  fun ⟨j, hj, _⟩ => M.not_lt_zero j hj

/-- `Σ₀ᴮ` formula asserting `S = strAdd A B` on all bits `< vBnd`. -/
@[expose] def strAddEqF {Γ : List Sort2} (vS vA vB : ScopedVar Γ .str) (vBnd : L2NumTerm Γ) :
    BoundedFormula2 Γ :=
  .bAllNum vBnd
    (.iff (.bit (.there vS) (.var .here))
      (.iff (.iff (.bit (.there vA) (.var .here)) (.not (.bit (.there vB) (.var .here))))
        (.not (strCarryF (.var .here) (.there vA) (.there vB)))))

/-! ### 2. Empty String, Unit String, and Prefix Truncation in `V^r` -/

namespace ViModel

variable {r : ℕ} (N : ViModel.{u} r)

/-- Two strings of length `≤ L` that agree on all bits `< L` are equal. -/
theorem str_eq_of_len_le_of_bit_iff {X Y : N.Str} {L : N.Num}
    (hX : N.le (N.len X) L) (hY : N.le (N.len Y) L)
    (h : ∀ j : N.Num, N.lt j L → (N.bit X j ↔ N.bit Y j)) : X = Y :=
  N.str_ext fun j => by
    by_cases hj : N.lt j L
    · exact h j hj
    · exact iff_of_false (fun hx => hj (N.lt_of_lt_of_le (N.l1 X j hx) hX))
        (fun hy => hj (N.lt_of_lt_of_le (N.l1 Y j hy) hY))

/-- The unique empty string `∅` of length `0` in `N.Str`. -/
noncomputable def emptyStr : N.Str := N.exists_emptyStr.choose

/-- `|N.emptyStr| = 0`. -/
@[simp, scoped grind =]
theorem emptyStr_len : N.len N.emptyStr = N.zero := N.exists_emptyStr.choose_spec.1

/-- Every bit of `N.emptyStr` is false. -/
@[simp]
theorem emptyStr_bit (i : N.Num) : ¬ N.bit N.emptyStr i := N.exists_emptyStr.choose_spec.2 i

/-- `X = N.emptyStr ↔ |X| = 0`. -/
theorem eq_emptyStr_iff {X : N.Str} : X = N.emptyStr ↔ N.len X = N.zero :=
  ⟨fun h => h ▸ N.emptyStr_len, fun h => N.str_ext fun i =>
    ⟨fun hi => absurd (h ▸ N.l1 X i hi) (N.not_lt_zero i), fun hi => absurd hi (N.emptyStr_bit i)⟩⟩

/-- The empty string is least under `strLe` ([CookNguyen2010], §8C Exercise 8.40(c)). -/
@[simp] theorem emptyStr_strLe (X : N.Str) : N.strLe N.emptyStr X :=
  N.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ => N.emptyStr_bit m hEm

private lemma exists_oneStr :
    ∃ O : N.Str, N.le (N.len O) N.one ∧ ∀ z : N.Num, N.bit O z ↔ z = N.zero := by
  obtain ⟨O, hlen, hbit⟩ := N.comp0 (.eqNum (.var .here) .zero) (by trivial) ScopedEnv.empty N.one
  exact ⟨O, hlen, fun z => (hbit z).trans ⟨(·.2), fun h => ⟨h ▸ N.zero_lt_one, h⟩⟩⟩

/-- The singleton-bit string `{0}` representing `1` in binary. -/
noncomputable def oneStr : N.Str := N.exists_oneStr.choose

/-- Bit specification of `N.oneStr`: `N.oneStr(i) ↔ i = 0`. -/
@[simp, scoped grind =]
theorem oneStr_bit (i : N.Num) : N.bit N.oneStr i ↔ i = N.zero :=
  N.exists_oneStr.choose_spec.2 i

/-- `|N.oneStr| = 1`. -/
@[simp, scoped grind =]
theorem oneStr_len : N.len N.oneStr = N.one :=
  N.b7 _ _ N.exists_oneStr.choose_spec.1
    (N.succ_le_of_lt (N.l1 _ N.zero ((N.oneStr_bit N.zero).mpr rfl)) |> fun h => by
      rwa [N.zero_add] at h)

private lemma oneStr_ne_emptyStr : N.oneStr ≠ N.emptyStr := fun h =>
  N.emptyStr_bit N.zero (h ▸ (N.oneStr_bit N.zero).mpr rfl)

private lemma oneStr_strLe_of_ne_empty {X : N.Str} (hX : X ≠ N.emptyStr) : N.strLe N.oneStr X := by
  refine N.strLe_iff_not_strLt.mpr fun ⟨m, hnXm, h1m, hhi⟩ => hX (N.str_ext fun j => ?_)
  have hm0 : m = N.zero := (N.oneStr_bit m).mp h1m
  subst hm0
  by_cases hj0 : j = N.zero
  · subst hj0
    exact ⟨fun h => absurd h hnXm, fun h => absurd h (N.emptyStr_bit N.zero)⟩
  · have h0j : N.lt N.zero j := N.zero_lt_of_ne_zero hj0
    rw [hhi j h0j, N.oneStr_bit]
    exact ⟨fun h => absurd h hj0, fun h => absurd h (N.emptyStr_bit j)⟩

private lemma exists_cutStr (X : N.Str) (k : N.Num) :
    ∃ C : N.Str, N.le (N.len C) k ∧ ∀ i : N.Num, N.bit C i ↔ N.lt i k ∧ N.bit X i :=
  N.comp0 (.bit (.there .here) (.var .here)) (by trivial) (ScopedEnv.cons X ScopedEnv.empty) k

/-- Prefix truncation `N.cutStr X k` keeping bits of `X` strictly below `k`. -/
noncomputable def cutStr (X : N.Str) (k : N.Num) : N.Str := (N.exists_cutStr X k).choose

/-- `|N.cutStr X k| ≤ k`. -/
theorem cutStr_len_le (X : N.Str) (k : N.Num) : N.le (N.len (N.cutStr X k)) k :=
  (N.exists_cutStr X k).choose_spec.1
scoped grind_pattern cutStr_len_le => N.len (N.cutStr X k)

/-- Bit specification of `N.cutStr X k`: `(N.cutStr X k)(i) ↔ i < k ∧ X(i)`. -/
@[simp, scoped grind =]
theorem cutStr_bit (X : N.Str) (k i : N.Num) :
    N.bit (N.cutStr X k) i ↔ N.lt i k ∧ N.bit X i := (N.exists_cutStr X k).choose_spec.2 i

/-- `|N.cutStr X k| ≤ |X|`. -/
theorem cutStr_len_le_len (X : N.Str) (k : N.Num) : N.le (N.len (N.cutStr X k)) (N.len X) := by
  by_cases h0 : N.len (N.cutStr X k) = N.zero
  · rw [h0]
    exact N.b9 _
  · obtain ⟨p, _, hp⟩ := N.b12 h0
    exact hp ▸ N.succ_le_of_lt (N.l1 X p ((N.cutStr_bit X k p).mp (N.l2 _ p hp)).2)
scoped grind_pattern cutStr_len_le_len => N.len (N.cutStr X k)

/-- Truncating to length `0` yields `N.emptyStr`. -/
@[simp, scoped grind =]
theorem cutStr_zero (X : N.Str) : N.cutStr X N.zero = N.emptyStr :=
  N.eq_emptyStr_iff.mpr (N.eq_zero_of_le_zero (N.cutStr_len_le X N.zero))

/-- Truncating above `|X|` leaves `X` unchanged. -/
@[scoped grind =]
theorem cutStr_of_len_le {X : N.Str} {k : N.Num} (h : N.le (N.len X) k) : N.cutStr X k = X :=
  N.str_ext fun i => (N.cutStr_bit X k i).trans
    ⟨(·.2), fun hi => ⟨N.lt_of_lt_of_le (N.l1 X i hi) h, hi⟩⟩

/-- Nested prefix truncation `N.cutStr (N.cutStr X a) b = N.cutStr X b` when `b ≤ a`. -/
@[scoped grind =]
theorem cutStr_cutStr_of_le (X : N.Str) {a b : N.Num} (h : N.le b a) :
    N.cutStr (N.cutStr X a) b = N.cutStr X b := N.str_ext fun z => by
  simp only [N.cutStr_bit]
  exact ⟨fun ⟨hzb, _, hX⟩ => ⟨hzb, hX⟩, fun ⟨hzb, hX⟩ => ⟨hzb, N.lt_of_lt_of_le hzb h, hX⟩⟩

/-! ### 3. Carry-Lookahead Binary Addition, Subtraction, and Successor in `V^r` -/

/-- Carry vanishes at positions `≥ L + 1` whenever both summands have length `≤ L`. -/
theorem not_strCarry_of_len_le {X Y : N.Str} {L i : N.Num}
    (hX : N.le (N.len X) L) (hY : N.le (N.len Y) L) (hi : N.le (N.add L N.one) i) :
    ¬ N.strCarry X Y i := by
  rintro ⟨j, _, hXj, _, hprop⟩
  exact (hprop L (N.lt_of_lt_of_le (N.l1 X j hXj) hX)
    (N.lt_of_lt_of_le (N.lt_succ_self L) hi)).elim
    (fun h => N.not_lt_of_le hX (N.l1 X L h)) (fun h => N.not_lt_of_le hY (N.l1 Y L h))

/-- Step recurrence for binary addition carries into `k + 1`. -/
theorem strCarry_succ_iff (X Y : N.Str) (k : N.Num) :
    N.strCarry X Y (N.add k N.one) ↔
      (N.bit X k ∧ N.bit Y k) ∨ ((N.bit X k ∨ N.bit Y k) ∧ N.strCarry X Y k) := by
  constructor
  · rintro ⟨j, hjk1, hXj, hYj, hprop⟩
    by_cases hjk : j = k
    · exact Or.inl (hjk ▸ ⟨hXj, hYj⟩)
    · have hjlt : N.lt j k := ⟨N.le_of_lt_succ hjk1, hjk⟩
      exact Or.inr ⟨hprop k hjlt (N.lt_succ_self k), j, hjlt, hXj, hYj,
        fun t hjt htk => hprop t hjt (N.lt_trans htk (N.lt_succ_self k))⟩
  · rintro (⟨hXk, hYk⟩ | ⟨hor, j, hjk, hXj, hYj, hprop⟩)
    · exact ⟨k, N.lt_succ_self k, hXk, hYk, fun t hkt htk1 =>
        absurd (N.le_of_lt_succ htk1) (N.not_le_of_lt hkt)⟩
    · refine ⟨j, N.lt_trans hjk (N.lt_succ_self k), hXj, hYj, fun t hjt htk1 => ?_⟩
      by_cases htk : t = k
      · exact htk ▸ hor
      · exact hprop t hjt ⟨N.le_of_lt_succ htk1, htk⟩

private lemma exists_strAdd (X Y : N.Str) :
    ∃ S : N.Str, N.le (N.len S) (N.add (N.add (N.len X) (N.len Y)) N.one) ∧
      ∀ i : N.Num, N.bit S i ↔
        ((N.bit X i ↔ ¬ N.bit Y i) ↔ ¬ N.strCarry X Y i) := by
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .iff (.iff (.bit (.there .here) (.var .here))
        (.not (.bit (.there (.there .here)) (.var .here))))
      (.not (strCarryF (.var .here) (.there .here) (.there (.there .here))))
  let b := N.add (N.add (N.len X) (N.len Y)) N.one
  obtain ⟨S, hlen, hbit⟩ := N.comp0 φ (by trivial)
    (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty)) b
  refine ⟨S, hlen, fun i => ?_⟩
  have hreal : φ.Realize N.toL2Interp
      (ScopedEnv.cons i (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty))) ↔
      ((N.bit X i ↔ ¬ N.bit Y i) ↔ ¬ N.strCarry X Y i) := by
    simp only [φ, BoundedFormula2.Realize, BoundedFormula2.realize_iff, N.realize_strCarryF,
      L2NumTerm.eval2, env_cons_num_here]
    rfl
  rw [hbit i, hreal]
  refine ⟨(·.2), fun h => ⟨N.not_le_iff_lt.mp fun hge => ?_, h⟩⟩
  have hnx : ¬ N.bit X i := fun hX =>
    N.not_lt_of_le (N.le_trans (N.le_trans (N.b8 _ _) (N.b8 _ _)) hge) (N.l1 X i hX)
  have hny : ¬ N.bit Y i := fun hY =>
    N.not_lt_of_le (N.le_trans (N.le_trans (N.le_add_left _ _) (N.b8 _ _)) hge) (N.l1 Y i hY)
  have hnc := N.not_strCarry_of_len_le (N.b8 (N.len X) (N.len Y))
    (N.le_add_left (N.len X) (N.len Y)) hge
  simp [hnx, hny, hnc] at h

/-- Carry-lookahead binary string addition `N.strAdd X Y` on `N.Str`
([CookNguyen2010], §4C eq. (47) and §8C Exercise 8.40). -/
noncomputable def strAdd (X Y : N.Str) : N.Str := (N.exists_strAdd X Y).choose

/-- Bit specification of binary string addition `N.strAdd X Y`. -/
theorem strAdd_bit (X Y : N.Str) (i : N.Num) :
    N.bit (N.strAdd X Y) i ↔ ((N.bit X i ↔ ¬ N.bit Y i) ↔ ¬ N.strCarry X Y i) :=
  (N.exists_strAdd X Y).choose_spec.2 i

/-- `|N.strAdd X Y| ≤ |X| + |Y| + 1`. -/
theorem strAdd_len_le (X Y : N.Str) :
    N.le (N.len (N.strAdd X Y)) (N.add (N.add (N.len X) (N.len Y)) N.one) :=
  (N.exists_strAdd X Y).choose_spec.1
scoped grind_pattern strAdd_len_le => N.len (N.strAdd X Y)

/-- Realization of `strAddEqF` coincides with `ρ vS = N.strAdd (ρ vA) (ρ vB)` under length
bounds `≤ vBnd`. -/
theorem realize_strAddEqF {Γ : List Sort2} (vS vA vB : ScopedVar Γ .str)
    (vBnd : L2NumTerm Γ) (ρ : Env N.Num N.Str Γ)
    (hS : N.le (N.len (ρ vS)) (vBnd.eval2 N.toL2Interp ρ))
    (hAB : N.le (N.len (N.strAdd (ρ vA) (ρ vB))) (vBnd.eval2 N.toL2Interp ρ)) :
    (strAddEqF vS vA vB vBnd).Realize N.toL2Interp ρ ↔ ρ vS = N.strAdd (ρ vA) (ρ vB) := by
  let S : N.Str := ρ vS
  let A : N.Str := ρ vA
  let B : N.Str := ρ vB
  simp only [strAddEqF, BoundedFormula2.Realize, BoundedFormula2.realize_iff, N.realize_strCarryF,
    L2NumTerm.eval2, env_cons_num_here, env_cons_num_there]
  change (∀ z : N.Num, N.lt z (vBnd.eval2 N.toL2Interp ρ) →
      (N.bit S z ↔ ((N.bit A z ↔ ¬ N.bit B z) ↔ ¬ N.strCarry A B z))) ↔ S = N.strAdd A B
  exact ⟨fun h => N.str_eq_of_len_le_of_bit_iff hS hAB fun i hi =>
      (h i hi).trans (N.strAdd_bit A B i).symm,
    fun h i _ => by rw [h, N.strAdd_bit]⟩

/-- If `|X| ≤ L` and `|Y| ≤ L`, then `|N.strAdd X Y| ≤ L + 1`. -/
theorem strAdd_len_le_of_le {X Y : N.Str} {L : N.Num} (hX : N.le (N.len X) L)
    (hY : N.le (N.len Y) L) : N.le (N.len (N.strAdd X Y)) (N.add L N.one) := by
  refine N.not_lt_iff_le.mp fun hlt => ?_
  obtain ⟨m, _, hm⟩ := N.b12 (x := N.len (N.strAdd X Y)) fun e => N.not_lt_zero _ (e ▸ hlt)
  have hLm : N.le (N.add L N.one) m := N.le_of_lt_succ (hm.symm ▸ hlt)
  have hnx : ¬ N.bit X m := fun h =>
    N.not_lt_of_le (N.le_trans hX (N.le_trans (N.b8 L N.one) hLm)) (N.l1 X m h)
  have hny : ¬ N.bit Y m := fun h =>
    N.not_lt_of_le (N.le_trans hY (N.le_trans (N.b8 L N.one) hLm)) (N.l1 Y m h)
  have hnc := N.not_strCarry_of_len_le hX hY hLm
  have hmbit := (N.strAdd_bit X Y m).mp (N.l2 _ m hm)
  simp [hnx, hny, hnc] at hmbit

/-- Commutativity of binary string addition. -/
theorem strAdd_comm (X Y : N.Str) : N.strAdd X Y = N.strAdd Y X := N.str_ext fun i => by
  rw [N.strAdd_bit, N.strAdd_bit, N.strCarry_comm]
  by_cases hX : N.bit X i <;> by_cases hY : N.bit Y i <;> by_cases hc : N.strCarry Y X i <;>
    simp [hX, hY, hc]

/-- Adding the empty string on the right is the identity. -/
@[simp, scoped grind =]
theorem strAdd_empty (X : N.Str) : N.strAdd X N.emptyStr = X := N.str_ext fun i => by
  rw [N.strAdd_bit]
  have hnc : ¬ N.strCarry X N.emptyStr i := fun ⟨_, _, _, h, _⟩ => N.emptyStr_bit _ h
  by_cases hX : N.bit X i <;> simp [N.emptyStr_bit, hnc, hX]

/-- Adding the empty string on the left is the identity. -/
@[simp, scoped grind =]
theorem empty_strAdd (X : N.Str) : N.strAdd N.emptyStr X = X :=
  (N.strAdd_comm _ X).trans (N.strAdd_empty X)

private lemma carry3_step_bool (x y z c1 c2 d1 d2 : Bool)
    (h1 : (c1 && c2) = (d1 && d2)) (h2 : (c1 || c2) = (d1 || d2)) :
    let s1 := xor (xor x y) c1
    let s2 := xor (xor y z) d1
    let c1' := (x && y) || ((x || y) && c1)
    let c2' := (s1 && z) || ((s1 || z) && c2)
    let d1' := (y && z) || ((y || z) && d1)
    let d2' := (x && s2) || ((x || s2) && d2)
    ((c1' && c2') = (d1' && d2')) ∧ ((c1' || c2') = (d1' || d2')) ∧
      (xor (xor s1 z) c2 = xor (xor x s2) d2) := by
  revert x y z c1 c2 d1 d2 h1 h2
  decide

private lemma decide_strAdd_bit (A B : N.Str) (k : N.Num)
    [Decidable (N.bit (N.strAdd A B) k)] [Decidable (N.bit A k)]
    [Decidable (N.bit B k)] [Decidable (N.strCarry A B k)] :
    decide (N.bit (N.strAdd A B) k) =
      xor (xor (decide (N.bit A k)) (decide (N.bit B k))) (decide (N.strCarry A B k)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, N.strAdd_bit]
  by_cases ha : N.bit A k <;> by_cases hb : N.bit B k <;> by_cases hc : N.strCarry A B k <;>
    simp [ha, hb, hc]

private lemma decide_strCarry_succ (A B : N.Str) (k : N.Num)
    [Decidable (N.strCarry A B (N.add k N.one))] [Decidable (N.bit A k)]
    [Decidable (N.bit B k)] [Decidable (N.strCarry A B k)] :
    decide (N.strCarry A B (N.add k N.one)) =
      ((decide (N.bit A k) && decide (N.bit B k)) ||
        ((decide (N.bit A k) || decide (N.bit B k)) && decide (N.strCarry A B k))) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, N.strCarry_succ_iff]
  simp

/-- Associativity of binary string addition `N.strAdd`. -/
theorem strAdd_assoc (X Y Z : N.Str) :
    N.strAdd (N.strAdd X Y) Z = N.strAdd X (N.strAdd Y Z) := by
  let S1 := N.strAdd X Y
  let S2 := N.strAdd Y Z
  let c1F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there .here) (.there (.there .here))
  let c2F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there (.there (.there (.there .here))))
      (.there (.there (.there .here)))
  let d1F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there (.there .here)) (.there (.there (.there .here)))
  let d2F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there .here) (.there (.there (.there (.there (.there .here)))))
  let φ : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    .and (.iff (.and c1F c2F) (.and d1F d2F)) (.iff (.or c1F c2F) (.or d1F d2F))
  let ρ : Env N.Num N.Str [.str, .str, .str, .str, .str] :=
    ScopedEnv.cons X (ScopedEnv.cons Y (ScopedEnv.cons Z
      (ScopedEnv.cons S1 (ScopedEnv.cons S2 ScopedEnv.empty))))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      ((N.strCarry X Y k ∧ N.strCarry S1 Z k ↔ N.strCarry Y Z k ∧ N.strCarry X S2 k) ∧
        (N.strCarry X Y k ∨ N.strCarry S1 Z k ↔ N.strCarry Y Z k ∨ N.strCarry X S2 k)) := by
    simp only [φ, c1F, c2F, d1F, d2F, ρ, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
      N.realize_strCarryF, L2NumTerm.eval2, env_cons_num_here]
    rfl
  have hind (k : N.Num) :
      (N.strCarry X Y k ∧ N.strCarry S1 Z k ↔ N.strCarry Y Z k ∧ N.strCarry X S2 k) ∧
      (N.strCarry X Y k ∨ N.strCarry S1 Z k ↔ N.strCarry Y Z k ∨ N.strCarry X S2 k) :=
    (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB r) ρ
      ((hreal N.zero).mpr (by simp [N.strCarry_zero]))
      (fun k ih => (hreal (N.add k N.one)).mpr (by
        classical
        obtain ⟨h1, h2⟩ := (hreal k).mp ih
        have hb := carry3_step_bool (decide (N.bit X k)) (decide (N.bit Y k)) (decide (N.bit Z k))
          (decide (N.strCarry X Y k)) (decide (N.strCarry S1 Z k))
          (decide (N.strCarry Y Z k)) (decide (N.strCarry X S2 k))
          (Bool.eq_iff_iff.mpr (by simpa using h1)) (Bool.eq_iff_iff.mpr (by simpa using h2))
        have h1' := hb.1
        have h2' := hb.2.1
        dsimp only [S1, S2] at h1' h2'
        simp only [← N.decide_strAdd_bit, ← N.decide_strCarry_succ] at h1' h2'
        exact ⟨by simpa using Bool.eq_iff_iff.mp h1', by simpa using Bool.eq_iff_iff.mp h2'⟩)) k)
  refine N.str_ext fun k => ?_
  classical
  obtain ⟨h1, h2⟩ := hind k
  have hb := (carry3_step_bool (decide (N.bit X k)) (decide (N.bit Y k)) (decide (N.bit Z k))
    (decide (N.strCarry X Y k)) (decide (N.strCarry S1 Z k))
    (decide (N.strCarry Y Z k)) (decide (N.strCarry X S2 k))
    (Bool.eq_iff_iff.mpr (by simpa using h1)) (Bool.eq_iff_iff.mpr (by simpa using h2))).2.2
  dsimp only [S1, S2] at hb
  simp only [← N.decide_strAdd_bit] at hb
  exact (decide_eq_true_iff.symm.trans (iff_of_eq (congrArg (· = true) hb))).trans
    decide_eq_true_iff

/-- Binary string successor `N.strSucc X = X + 1`. -/
noncomputable def strSucc (X : N.Str) : N.Str := N.strAdd X N.oneStr

/-- Defining equation of `N.strSucc`. -/
theorem strSucc_eq_strAdd (X : N.Str) : N.strSucc X = N.strAdd X N.oneStr := by rfl

/-- `N.strSucc N.emptyStr = N.oneStr`. -/
@[simp, scoped grind =]
theorem strSucc_empty : N.strSucc N.emptyStr = N.oneStr := N.empty_strAdd N.oneStr

/-- `N.strAdd X (N.strSucc Y) = N.strSucc (N.strAdd X Y)`. -/
theorem strAdd_strSucc (X Y : N.Str) : N.strAdd X (N.strSucc Y) = N.strSucc (N.strAdd X Y) :=
  (N.strAdd_assoc X Y N.oneStr).symm

/-- Bit specification of `N.strSucc A`: bit `j` flips iff all lower bits `< j` of `A` are `1`. -/
theorem strSucc_bit_iff (A : N.Str) (j : N.Num) :
    N.bit (N.strSucc A) j ↔ (N.bit A j ↔ ¬ ∀ t : N.Num, N.lt t j → N.bit A t) := by
  unfold strSucc
  rw [N.strAdd_bit, N.oneStr_bit]
  have hc : N.strCarry A N.oneStr j ↔ N.lt N.zero j ∧ ∀ t : N.Num, N.lt t j → N.bit A t := by
    constructor
    · rintro ⟨u, huj, hAu, h1u, hprop⟩
      have hu0 : u = N.zero := (N.oneStr_bit u).mp h1u
      subst hu0
      refine ⟨huj, fun t htj => ?_⟩
      by_cases ht0 : t = N.zero
      · exact ht0 ▸ hAu
      · exact (hprop t (N.zero_lt_of_ne_zero ht0) htj).resolve_right
          fun h => ht0 ((N.oneStr_bit t).mp h)
    · rintro ⟨h0j, hall⟩
      exact ⟨N.zero, h0j, hall N.zero h0j, (N.oneStr_bit N.zero).mpr rfl,
        fun t _ htj => Or.inl (hall t htj)⟩
  rw [hc]
  by_cases hj0 : j = N.zero
  · subst hj0
    simp [N.not_lt_zero]
  · have h0j := N.zero_lt_of_ne_zero hj0
    by_cases hA : N.bit A j <;> by_cases hall : ∀ t : N.Num, N.lt t j → N.bit A t <;>
      simp [hj0, h0j, hA, hall]

/-- Strict positivity of addition: `D ≠ 0 → A < A + D`. -/
theorem strLt_strAdd_of_ne_zero (A : N.Str) {D : N.Str} (hD : D ≠ N.emptyStr) :
    N.strLt A (N.strAdd A D) := by
  have hexD : ∃ p : N.Num, N.bit D p := by
    obtain ⟨p, _, hp⟩ := N.b12 (x := N.len D) fun h0 => hD (N.eq_emptyStr_iff.mpr h0)
    exact ⟨p, N.l2 D p hp⟩
  obtain ⟨p, hDp⟩ := hexD
  let b := N.add (N.add (N.len A) (N.len D)) N.one
  have hpb : N.le p b := N.le_trans (N.le_trans (N.l1 D p hDp).1 (N.le_add_left _ _)) (N.b8 _ _)
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .or (.bit (.there (.there .here)) (.var .here))
      (strCarryF (.var .here) (.there .here) (.there (.there .here)))
  let ρ : Env N.Num N.Str [.str, .str] := ScopedEnv.cons A (ScopedEnv.cons D ScopedEnv.empty)
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      N.bit D k ∨ N.strCarry A D k := by
    simp only [φ, ρ, BoundedFormula2.Realize, N.realize_strCarryF, L2NumTerm.eval2,
      env_cons_num_here]
    rfl
  obtain ⟨m, _, hmφ, hmax⟩ := N.sigmaIB_max φ ((by trivial : φ.IsSigma0B).toSigmaB r) ρ hpb
    ((hreal p).mpr (Or.inl hDp))
  have hhi (j : N.Num) (hmj : N.lt m j) : ¬ N.bit D j ∧ ¬ N.strCarry A D j := by
    rcases N.b10 j b with hjb | hbj
    · exact not_or.mp (fun h => hmax j hmj hjb ((hreal j).mpr h))
    · exact ⟨fun h => N.not_lt_of_le (N.le_trans (N.le_trans (N.le_add_left _ _) (N.b8 _ _)) hbj)
          (N.l1 D j h), N.not_strCarry_of_len_le (N.b8 _ _) (N.le_add_left _ _) hbj⟩
  have hnc1 : ¬ N.strCarry A D (N.add m N.one) := (hhi _ (N.lt_succ_self m)).2
  rw [N.strCarry_succ_iff] at hnc1
  have hmor := (hreal m).mp hmφ
  have hnAm : ¬ N.bit A m := fun hAm => hnc1 (hmor.elim (fun hDm => Or.inl ⟨hAm, hDm⟩)
    (fun hcm => Or.inr ⟨Or.inl hAm, hcm⟩))
  have hSDm : N.bit (N.strAdd A D) m := by
    rw [N.strAdd_bit]
    rcases hmor with hDm | hcm
    · have hncm : ¬ N.strCarry A D m := fun hcm => hnc1 (Or.inr ⟨Or.inr hDm, hcm⟩)
      simp [hnAm, hDm, hncm]
    · have hnDm : ¬ N.bit D m := fun hDm => hnc1 (Or.inr ⟨Or.inr hDm, hcm⟩)
      simp [hnAm, hnDm, hcm]
  refine ⟨m, hnAm, hSDm, fun j hmj => ?_⟩
  obtain ⟨hnDj, hncj⟩ := hhi j hmj
  rw [N.strAdd_bit]
  by_cases hAj : N.bit A j <;> simp [hAj, hnDj, hncj]

private def strBorrow (Z Y : N.Str) (i : N.Num) : Prop :=
  ∃ j : N.Num, N.lt j i ∧ ¬ N.bit Z j ∧ N.bit Y j ∧
    ∀ k : N.Num, N.lt j k → N.lt k i → (N.bit Z k → N.bit Y k)

private def strBorrowF {Γ : List Sort2} (vi : L2NumTerm Γ) (vZ vY : ScopedVar Γ .str) :
    BoundedFormula2 Γ :=
  .bExNum vi (.and (.and (.not (.bit (.there vZ) (.var .here))) (.bit (.there vY) (.var .here)))
    (.bAllNum (vi.ren .there) (.imp (.ltNum (.var (.there .here)) (.var .here))
      (.imp (.bit (.there (.there vZ)) (.var .here)) (.bit (.there (.there vY)) (.var .here))))))

private lemma realize_strBorrowF {Γ : List Sort2} (vi : L2NumTerm Γ) (vZ vY : ScopedVar Γ .str)
    (ρ : Env N.Num N.Str Γ) :
    (strBorrowF vi vZ vY).Realize N.toL2Interp ρ ↔
      N.strBorrow (ρ vZ) (ρ vY) (vi.eval2 N.toL2Interp ρ) := by
  simp only [strBorrowF, strBorrow, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, L2NumTerm.eval2_ren_num1]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun k hjk hki => h3 k hki hjk⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun k hki hjk => h3 k hjk hki⟩⟩

private lemma strBorrow_succ_iff (Z Y : N.Str) (k : N.Num) :
    N.strBorrow Z Y (N.add k N.one) ↔
      (¬ N.bit Z k ∧ N.bit Y k) ∨ ((N.bit Z k → N.bit Y k) ∧ N.strBorrow Z Y k) := by
  constructor
  · rintro ⟨j, hjk1, hnZj, hYj, hprop⟩
    by_cases hjk : j = k
    · exact Or.inl (hjk ▸ ⟨hnZj, hYj⟩)
    · have hjlt : N.lt j k := ⟨N.le_of_lt_succ hjk1, hjk⟩
      exact Or.inr ⟨hprop k hjlt (N.lt_succ_self k), j, hjlt, hnZj, hYj,
        fun t hjt htk => hprop t hjt (N.lt_trans htk (N.lt_succ_self k))⟩
  · rintro (⟨hnZk, hYk⟩ | ⟨himp, j, hjk, hnZj, hYj, hprop⟩)
    · exact ⟨k, N.lt_succ_self k, hnZk, hYk, fun t hkt htk1 =>
        absurd (N.le_of_lt_succ htk1) (N.not_le_of_lt hkt)⟩
    · refine ⟨j, N.lt_trans hjk (N.lt_succ_self k), hnZj, hYj, fun t hjt htk1 => ?_⟩
      by_cases htk : t = k
      · exact htk ▸ himp
      · exact hprop t hjt ⟨N.le_of_lt_succ htk1, htk⟩

private lemma strBorrow_of_len_le {Z Y : N.Str} (hYZ : N.strLe Y Z) {i : N.Num}
    (hi : N.le (N.len Z) i) : ¬ N.strBorrow Z Y i := by
  rintro ⟨j, hji, hnZj, hYj, hprop⟩
  rcases hYZ with rfl | ⟨m, hnYm, hZm, hhi⟩
  · exact hnZj hYj
  · have hjm : N.lt j m := N.not_le_iff_lt.mp fun hmj => by
      by_cases heq : m = j
      · exact hnZj (heq ▸ hZm)
      · exact hnZj ((hhi j ⟨hmj, heq⟩).mp hYj)
    exact hnYm (hprop m hjm (N.lt_of_lt_of_le (N.l1 Z m hZm) hi) hZm)

private lemma exists_strSub (Z Y : N.Str) :
    ∃ D : N.Str, N.le (N.len D) (N.len Z) ∧
      ∀ i : N.Num, N.lt i (N.len Z) →
        (N.bit D i ↔ ((N.bit Z i ↔ ¬ N.bit Y i) ↔ ¬ N.strBorrow Z Y i)) := by
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .iff (.iff (.bit (.there .here) (.var .here))
        (.not (.bit (.there (.there .here)) (.var .here))))
      (.not (strBorrowF (.var .here) (.there .here) (.there (.there .here))))
  obtain ⟨D, hlen, hbit⟩ := N.comp0 φ (by trivial)
    (ScopedEnv.cons Z (ScopedEnv.cons Y ScopedEnv.empty)) (N.len Z)
  refine ⟨D, hlen, fun i hi => ?_⟩
  rw [hbit i]
  simp only [φ, BoundedFormula2.Realize, BoundedFormula2.realize_iff, N.realize_strBorrowF,
    L2NumTerm.eval2, env_cons_num_here, hi, true_and]
  rfl

/-- Borrow-lookahead binary string difference `N.strSub Z Y` (exact when `Y ≤ Z`). -/
noncomputable def strSub (Z Y : N.Str) : N.Str := (N.exists_strSub Z Y).choose

/-- `Y ≤ Z → N.strAdd (N.strSub Z Y) Y = Z`. -/
theorem strSub_add_cancel {Y Z : N.Str} (hYZ : N.strLe Y Z) :
    N.strAdd (N.strSub Z Y) Y = Z := by
  let D := N.strSub Z Y
  have hDbit (i : N.Num) : N.bit D i ↔ ((N.bit Z i ↔ ¬ N.bit Y i) ↔ ¬ N.strBorrow Z Y i) := by
    by_cases hi : N.lt i (N.len Z)
    · exact (N.exists_strSub Z Y).choose_spec.2 i hi
    · have hge : N.le (N.len Z) i := N.not_lt_iff_le.mp hi
      have hnD : ¬ N.bit D i := fun h =>
        hi (N.lt_of_lt_of_le (N.l1 D i h) (N.exists_strSub Z Y).choose_spec.1)
      have hnZ : ¬ N.bit Z i := fun h => hi (N.l1 Z i h)
      have hnY : ¬ N.bit Y i := fun h => hi (N.lt_of_lt_of_le (N.l1 Y i h) (N.len_le_of_strLe hYZ))
      have hnb : ¬ N.strBorrow Z Y i := N.strBorrow_of_len_le hYZ hge
      simp [hnD, hnZ, hnY, hnb]
  let φ : BoundedFormula2 [.num, .str, .str, .str] :=
    .iff (strCarryF (.var .here) (.there .here) (.there (.there .here)))
      (strBorrowF (.var .here) (.there (.there (.there .here))) (.there (.there .here)))
  let ρ : Env N.Num N.Str [.str, .str, .str] :=
    ScopedEnv.cons D (ScopedEnv.cons Y (ScopedEnv.cons Z ScopedEnv.empty))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      (N.strCarry D Y k ↔ N.strBorrow Z Y k) := by
    simp only [φ, ρ, BoundedFormula2.realize_iff, N.realize_strCarryF, N.realize_strBorrowF,
      L2NumTerm.eval2, env_cons_num_here]
    rfl
  have hcb (k : N.Num) : N.strCarry D Y k ↔ N.strBorrow Z Y k :=
    (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB r) ρ
      ((hreal N.zero).mpr (by simp [N.strCarry_zero, strBorrow, N.not_lt_zero]))
      (fun k ih => (hreal (N.add k N.one)).mpr (by
        rw [N.strCarry_succ_iff, N.strBorrow_succ_iff, hDbit k, (hreal k).mp ih]
        by_cases hZ : N.bit Z k <;> by_cases hY : N.bit Y k <;>
          by_cases hb : N.strBorrow Z Y k <;> simp [hZ, hY, hb])) k)
  refine N.str_ext fun i => ?_
  rw [N.strAdd_bit, hDbit i, hcb i]
  by_cases hZ : N.bit Z i <;> by_cases hY : N.bit Y i <;>
    by_cases hb : N.strBorrow Z Y i <;> simp [hZ, hY, hb]

/-- Strict addition compatibility of `strLt` on the right: `X < Y → X + Z < Y + Z`. -/
theorem strAdd_strLt_strAdd_right {X Y : N.Str} (hXY : N.strLt X Y) (Z : N.Str) :
    N.strLt (N.strAdd X Z) (N.strAdd Y Z) := by
  have hDne : N.strSub Y X ≠ N.emptyStr := fun h0 =>
    N.strLt_irrefl X
      (((N.strSub_add_cancel (Or.inr hXY)).symm.trans (by rw [h0, N.empty_strAdd])) ▸ hXY)
  have hY : N.strAdd Y Z = N.strAdd (N.strAdd X Z) (N.strSub Y X) :=
    calc N.strAdd Y Z
      _ = N.strAdd (N.strAdd (N.strSub Y X) X) Z := by rw [N.strSub_add_cancel (Or.inr hXY)]
      _ = N.strAdd (N.strAdd X Z) (N.strSub Y X) := by
        rw [N.strAdd_comm (N.strSub Y X) X, N.strAdd_assoc,
          N.strAdd_comm (N.strSub Y X) Z, ← N.strAdd_assoc]
  rw [hY]
  exact N.strLt_strAdd_of_ne_zero (N.strAdd X Z) hDne

/-- Bidirectional addition compatibility `X + Z ≤ Y + Z ↔ X ≤ Y`
([CookNguyen2010], §8C Exercise 8.40(d)). -/
theorem strAdd_strLe_strAdd_iff (X Y Z : N.Str) :
    N.strLe (N.strAdd X Z) (N.strAdd Y Z) ↔ N.strLe X Y :=
  ⟨fun h => (N.strLt_trichotomy X Y).elim Or.inl fun h' => h'.elim Or.inr fun hyx =>
      absurd (N.strAdd_strLt_strAdd_right hyx Z) (N.strLe_iff_not_strLt.mp h),
    fun h => h.elim (· ▸ Or.inl rfl) fun hxy => Or.inr (N.strAdd_strLt_strAdd_right hxy Z)⟩

/-- `X ≤ X + Y` for binary string addition. -/
theorem strLe_strAdd_right (X Y : N.Str) : N.strLe X (N.strAdd X Y) := by
  have h := (N.strAdd_strLe_strAdd_iff N.emptyStr Y X).mpr (N.emptyStr_strLe Y)
  rwa [N.empty_strAdd, N.strAdd_comm Y X] at h
scoped grind_pattern strLe_strAdd_right => N.strAdd X Y

/-- `X < N.strSucc X`. -/
theorem strLt_strSucc (X : N.Str) : N.strLt X (N.strSucc X) :=
  N.strLt_strAdd_of_ne_zero X N.oneStr_ne_emptyStr
scoped grind_pattern strLt_strSucc => N.strSucc X

/-- No string lies strictly between `X` and `N.strSucc X`: `N.strSucc X ≤ Z ↔ X < Z`. -/
theorem strLe_strSucc_iff {X Z : N.Str} : N.strLe (N.strSucc X) Z ↔ N.strLt X Z := by
  refine ⟨fun h => h.elim (· ▸ N.strLt_strSucc X) (N.strLt_trans (N.strLt_strSucc X)), fun h => ?_⟩
  have hDne : N.strSub Z X ≠ N.emptyStr := fun h0 =>
    N.strLt_irrefl X
      (((N.strSub_add_cancel (Or.inr h)).symm.trans (by rw [h0, N.empty_strAdd])) ▸ h)
  have h1D : N.strLe N.oneStr (N.strSub Z X) := N.oneStr_strLe_of_ne_empty hDne
  have hsum := (N.strAdd_strLe_strAdd_iff N.oneStr (N.strSub Z X) X).mpr h1D
  rwa [N.strAdd_comm N.oneStr X, N.strSub_add_cancel (Or.inr h)] at hsum

/-- In any `V^r` model, `N.IsStrSucc X Y ↔ Y = N.strSucc X`. -/
theorem isStrSucc_iff_eq_strSucc {X Y : N.Str} : N.IsStrSucc X Y ↔ Y = N.strSucc X :=
  ⟨fun ⟨hXY, hmin⟩ => N.strLe_antisymm (hmin _ (N.strLt_strSucc X)) (N.strLe_strSucc_iff.mpr hXY),
    fun h => h ▸ ⟨N.strLt_strSucc X, fun _ hZ => N.strLe_strSucc_iff.mpr hZ⟩⟩

end ViModel

end Cslib.Logic.BoundedArithmetic
