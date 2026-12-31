/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Arith

/-!
# Two-Sorted Bounded Arithmetic Hierarchy Inclusions, `TV^i`, and `VPV` Bridges

This module builds on `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` and
`CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Arith.lean` to define `TViModel` / `TV0Model`
and prove the main hierarchy relationships of Cook and Nguyen ([CookNguyen2010], Chapters 5, 6,
and 8):

* `V^i ≤ TV^i ≤ V^{i+1}` for every `i : ℕ` (specializing to `V^0 ≤ TV^0 ≤ V^1 ≤ TV^1 ≤ V^2`).
* Derived schemes in `TV^i`: `Σᵢᴮ-IND` (`i ≥ 0`), `Σᵢ₊₁ᴮ-SMAX`, `Σᵢ₊₁ᴮ-SMIN`, `Σ₀ᴮ-BIT-REC`,
  and `Σᵢ₊₁ᴮ-COMP` (`i ≥ 1`).
* Bridges from `VPV`: `TV^0 ≤ VPV` and `Σ₀ᴮ-BIT-REC` directly via `limRecVal`.
* Standard `(ℕ, ℕ)` model `standardTViModel` witnessing consistency for `TV^i`.

All theorem, lemma, and definition locators for `[CookNguyen2010]` follow the September 3, 2008
author draft numbering (verified against `manual/sources/bounded-arithmetic.md`). Note that the
2008 draft states Theorem 8.42 (`Σᵢᴮ-SMIN`/`SMAX` in `TV^i`) and Theorem 8.52 (`Σ₀ᴮ-BIT-REC` in
`TV^0`) for `i ≥ 0`, whereas the `SIND` witness formula in Theorem 8.42 is `Σ₁ᴮ` at `i = 0`;
accordingly `TViModel.sigmaIB_smax`, `TViModel.sigmaIB_smin`, and `TViModel.sigma0B_bitRec` are
formalized soundly for `TV^{i+1}` (`i ≥ 1`), while `VPVModel.sigma0B_bitRec` and
`VPVModel.toTV0Model` establish `Σ₀ᴮ-BIT-REC` and `TV^0 ≤ VPV` directly in `VPVModel`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.TViModel`, `TV0Model`: named-field models for
  `TV^i = V^0 + Σᵢᴮ-SIND` ([CookNguyen2010], §8C Definitions 8.35-8.36).
* `Cslib.Logic.BoundedArithmetic.ViModel.toTViModel`, `TViModel.toTViModelLe`, `TViModel.toVi`,
  `VPVModel.toTV0Model`: canonical exposed model-inclusion maps across `V^i`, `TV^i`, and `VPV`.
* `Cslib.Logic.BoundedArithmetic.standardTViModel`: exposed standard `(ℕ, ℕ)` model witness for
  every hierarchy level `i`.

## Main results

* `Cslib.Logic.BoundedArithmetic.ViModel.sigmaIB_sind`: `V^{i+1} ⊢ Σᵢᴮ-SIND` (`TV^i ≤ V^{i+1}`).
* `Cslib.Logic.BoundedArithmetic.TViModel.sigmaIB_ind`, `TViModel.sigmaIB_smax`,
  `TViModel.sigmaIB_smin`, `TViModel.sigma0B_bitRec`, `TViModel.sigmaIB_comp`: `TV^i`
  bootstrapping ([CookNguyen2010], §8C Lemma 8.37, Theorem 8.42 for `i ≥ 1`, Definition 8.51, and
  Theorem 8.52 proved soundly at `TV^{i+1}`).
* `Cslib.Logic.BoundedArithmetic.VPVModel.sigma0B_bitRec`, `VPVModel.sigma0B_sind`:
  `Σ₀ᴮ-BIT-REC` and `TV^0 ≤ VPV` ([CookNguyen2010], §8C.1 Theorem 8.48, §8C.2 Definition 8.51).

## References

* [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010] (September 3,
  2008 author draft numbering).
* Edward Lockhart, `https://github.com/cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
  `cc40325c6eb885d36fc476337a7fc609326ccc66`, Apache-2.0): base `VPV` syntax, semantics,
  `VPVModel`, and `standardVPVModel` imported via
  `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` and
  `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Arith.lean`.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

universe u

private def skip2Ren {s₀ s₁ s₂ : Sort2} {Δ : List Sort2} :
    ∀ {s : Sort2}, ScopedVar (s₀ :: Δ) s → ScopedVar (s₀ :: s₁ :: s₂ :: Δ) s
  | _, .here => .here
  | _, .there v => .there (.there (.there v))

private theorem realize_ren_eq (I : L2Interp.{u}) {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) (φ : BoundedFormula2 Γ)
    {ρ₁ : Env I.Num I.Str Δ} (ρ₂ : Env I.Num I.Str Γ)
    (h : ∀ {s : Sort2} (v : ScopedVar Γ s), ρ₁ (r v) = ρ₂ v) :
    (φ.ren r).Realize I ρ₁ ↔ φ.Realize I ρ₂ := by
  rw [BoundedFormula2.realize_ren, BoundedFormula2.envPull_eq r ρ₂ h]

/-! ### 1. `TV^i` Models, Bit-Level Power-of-Two Addition, and `TV^i ≤ V^{i+1}` -/

/-- A model of Cook and Nguyen's string-induction theory `TV^i = V^0 + Σᵢᴮ-SIND`
([CookNguyen2010], §8C Definitions 8.35-8.36). -/
structure TViModel (i : ℕ) extends V0Model.{u} where
  /-- `Σᵢᴮ-SIND`: induction along the binary string order up to `Y` for `Σᵢᴮ` formulas. -/
  sind : ∀ {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)), φ.IsSigmaB i →
    ∀ (ρ : Env Num Str Δ) (Y : Str),
      (∀ E : Str, len E = zero → φ.Realize toL2Interp (ScopedEnv.cons E ρ)) →
      (∀ X X' : Str, toL2Interp.strLt X Y → toL2Interp.IsStrSucc X X' →
        φ.Realize toL2Interp (ScopedEnv.cons X ρ) → φ.Realize toL2Interp (ScopedEnv.cons X' ρ)) →
      φ.Realize toL2Interp (ScopedEnv.cons Y ρ)

/-- The base string-induction theory `TV^0 = V^0 + Σ₀ᴮ-SIND` ([CookNguyen2010], §8C
Definition 8.36). -/
abbrev TV0Model.{v} := TViModel.{v} 0

private def IsAddPow2 (I : L2Interp.{u}) (L U : I.Str) (r n : I.Num) : Prop :=
  ∃ q : I.Num, I.le r q ∧ I.le q n ∧ ¬ I.bit L q ∧
    (∀ t : I.Num, I.le r t → I.lt t q → I.bit L t) ∧
    I.le (I.len U) (I.add n I.one) ∧
    (∀ j : I.Num, I.bit U j ↔ j = q ∨ (I.lt q j ∧ I.bit L j))

namespace ViModel

private theorem exists_setBit {i : ℕ} (M : ViModel.{u} i) {L : M.Str} {p n : M.Num}
    (hL : M.le (M.len L) n) (hpn : M.lt p n) :
    ∃ X : M.Str, M.le (M.len X) n ∧ ∀ j : M.Num, M.bit X j ↔ M.bit L j ∨ j = p := by
  let ψ : BoundedFormula2 [.num, .num, .str] :=
    .or (.bit (.there (.there .here)) (.var .here)) (.eqNum (.var .here) (.var (.there .here)))
  obtain ⟨X, hXlen, hXbit⟩ := M.comp0 ψ (by trivial)
    (ScopedEnv.cons p (ScopedEnv.cons L ScopedEnv.empty)) n
  refine ⟨X, hXlen, fun j => ?_⟩
  rw [hXbit j]
  change M.lt j n ∧ (M.bit L j ∨ j = p) ↔ _
  exact ⟨(·.2), fun h => ⟨h.elim (fun hL' => M.lt_of_lt_of_le (M.l1 L j hL') hL) (· ▸ hpn), h⟩⟩

private theorem exists_tailSetBit {i : ℕ} (M : ViModel.{u} i) {L : M.Str} {q n : M.Num}
    (hL : M.le (M.len L) n) (hqn : M.lt q n) :
    ∃ U : M.Str, M.le (M.len U) n ∧ ∀ j : M.Num, M.bit U j ↔ j = q ∨ (M.lt q j ∧ M.bit L j) := by
  let ψ : BoundedFormula2 [.num, .num, .str] :=
    .or (.eqNum (.var .here) (.var (.there .here)))
      (.and (.ltNum (.var (.there .here)) (.var .here)) (.bit (.there (.there .here)) (.var .here)))
  obtain ⟨U, hUlen, hUbit⟩ := M.comp0 ψ (by trivial)
    (ScopedEnv.cons q (ScopedEnv.cons L ScopedEnv.empty)) n
  refine ⟨U, hUlen, fun j => ?_⟩
  rw [hUbit j]
  change M.lt j n ∧ (j = q ∨ M.lt q j ∧ M.bit L j) ↔ _
  exact ⟨(·.2), fun h => ⟨h.elim (· ▸ hqn) fun ⟨_, hLj⟩ => M.lt_of_lt_of_le (M.l1 L j hLj) hL, h⟩⟩

private theorem exists_bitFlip {i : ℕ} (M : ViModel.{u} i) (A : M.Str) (n : M.Num) :
    ∃ B : M.Str, M.le (M.len B) n ∧ ∀ j : M.Num, M.lt j n → (M.bit B j ↔ ¬ M.bit A j) := by
  obtain ⟨B, hBlen, hBbit⟩ := M.comp0 (.not (.bit (.there .here) (.var .here)))
    (by trivial) (ScopedEnv.cons A ScopedEnv.empty) n
  exact ⟨B, hBlen, fun j hj => by
    rw [hBbit j]
    exact ⟨(·.2), fun h => ⟨hj, h⟩⟩⟩

private theorem strLt_bitFlip {i : ℕ} (M : ViModel.{u} i) {n : M.Num} {X₁ X₂ Y₁ Y₂ : M.Str}
    (hX₂ : M.le (M.len X₂) n) (hY₂ : M.le (M.len Y₂) n)
    (h1 : ∀ j, M.lt j n → (M.bit Y₁ j ↔ ¬ M.bit X₁ j))
    (h2 : ∀ j, M.lt j n → (M.bit Y₂ j ↔ ¬ M.bit X₂ j))
    (hlt : M.strLt X₁ X₂) : M.strLt Y₂ Y₁ := by
  by_cases hY₁ : M.le (M.len Y₁) n
  · rcases hlt with ⟨m, hnX₁, hX₂m, hhi⟩
    have hmn : M.lt m n := M.lt_of_lt_of_le (M.l1 X₂ m hX₂m) hX₂
    refine ⟨m, fun hY₂m => ((h2 m hmn).mp hY₂m) hX₂m, (h1 m hmn).mpr hnX₁, fun j hj => ?_⟩
    by_cases hjn : M.lt j n
    · rw [h2 j hjn, h1 j hjn, hhi j hj]
    · exact ⟨fun h => absurd (M.lt_of_lt_of_le (M.l1 Y₂ j h) hY₂) hjn,
        fun h => absurd (M.lt_of_lt_of_le (M.l1 Y₁ j h) hY₁) hjn⟩
  · have hlt_len : M.lt n (M.len Y₁) := M.not_le_iff_lt.mp hY₁
    obtain ⟨q, _, hq⟩ := M.b12 fun h0 => M.not_lt_zero n (h0 ▸ hlt_len)
    have hnq : M.le n q := (M.b11 n q).mpr (hq.symm ▸ hlt_len)
    refine ⟨q, fun h => M.not_lt_of_le (M.le_trans hY₂ hnq) (M.l1 Y₂ q h), M.l2 Y₁ q hq,
      fun j hj => ⟨fun h => absurd (M.l1 Y₂ j h) (M.not_lt_of_le (M.le_trans hY₂
        (M.le_trans hnq hj.1))), fun h => absurd (M.l1 Y₁ j h)
          (M.not_lt_of_le (hq ▸ M.succ_le_of_lt hj))⟩⟩

private theorem strLe_fullStr_of_len_le {i : ℕ} (M : ViModel.{u} i) {X F : M.Str} {y : M.Num}
    (hX : M.le (M.len X) y) (hF : ∀ z, M.bit F z ↔ M.lt z y) : M.strLe X F :=
  M.strLe_iff_not_strLt.mpr fun ⟨m, hnF, hXm, _⟩ =>
    hnF ((hF m).mpr (M.lt_of_lt_of_le (M.l1 X m hXm) hX))

private theorem isAddPow2_unique {i : ℕ} (M : ViModel.{u} i) {L U₁ U₂ : M.Str} {r n : M.Num}
    (h1 : IsAddPow2 M.toL2Interp L U₁ r n) (h2 : IsAddPow2 M.toL2Interp L U₂ r n) : U₁ = U₂ := by
  rcases h1 with ⟨q₁, hrq₁, _, hnLq₁, hlow₁, _, hU₁⟩
  rcases h2 with ⟨q₂, hrq₂, _, hnLq₂, hlow₂, _, hU₂⟩
  have hq : q₁ = q₂ := M.b7 q₁ q₂
    (M.not_lt_iff_le.mp fun h21 => hnLq₂ (hlow₁ q₂ hrq₂ h21))
    (M.not_lt_iff_le.mp fun h12 => hnLq₁ (hlow₂ q₁ hrq₁ h12))
  subst hq
  exact M.str_ext fun j => (hU₁ j).trans (hU₂ j).symm

private theorem isAddPow2_zero_isStrSucc {i : ℕ} (M : ViModel.{u} i) {L U : M.Str} {n : M.Num}
    (h : IsAddPow2 M.toL2Interp L U M.zero n) : M.IsStrSucc L U := by
  rcases h with ⟨q, _, _, hnLq, hlow, _, hUbit⟩
  refine ⟨⟨q, hnLq, (hUbit q).mpr (Or.inl rfl), fun j hj => by
      rw [hUbit j]
      simp only [Ne.symm hj.2, hj, false_or, true_and]⟩, fun Z ⟨m, hnLm, hZm, hhi⟩ => ?_⟩
  have hqm : M.le q m := M.not_lt_iff_le.mp fun hmq => hnLm (hlow m (M.b9 m) hmq)
  by_cases heq : q = m
  · subst heq
    refine M.strLe_iff_not_strLt.mpr fun ⟨j, hnZj, hUj, _⟩ =>
      ((hUbit j).mp hUj).elim (fun e => hnZj (e ▸ hZm)) fun ⟨hqj, hLj⟩ => hnZj ((hhi j hqj).mp hLj)
  · have hlt : M.lt q m := ⟨hqm, heq⟩
    refine Or.inr ⟨m, fun hUm => ((hUbit m).mp hUm).elim (fun e => hlt.2 e.symm) (hnLm ·.2), hZm,
      fun j hj => ?_⟩
    rw [hUbit j]
    have hqj : M.lt q j := M.lt_trans hlt hj
    simp only [Ne.symm hqj.2, hqj, false_or, true_and]
    exact hhi j hj

private theorem exists_isAddPow2 {i : ℕ} (M : ViModel.{u} i) {L : M.Str} {r n : M.Num}
    (hL : M.le (M.len L) n) (hrn : M.le r n) : ∃ U : M.Str, IsAddPow2 M.toL2Interp L U r n := by
  let φ : BoundedFormula2 [.num, .num, .str] :=
    .and (.leNum (.var (.there .here)) (.var .here))
      (.not (.bit (.there (.there .here)) (.var .here)))
  obtain ⟨q, hqn, ⟨hrq, hnLq⟩, hmin⟩ := M.sigmaIB_min φ ((by trivial : φ.IsSigma0B).toSigmaB i)
    (ScopedEnv.cons r (ScopedEnv.cons L ScopedEnv.empty)) (y := n)
    ⟨hrn, fun h => M.not_lt_of_le hL (M.l1 L n h)⟩
  obtain ⟨U, hUlen, hUbit⟩ :=
    M.exists_tailSetBit (M.le_trans hL (M.b8 n M.one)) ((M.b11 q n).mp hqn)
  exact ⟨U, q, hrq, hqn, hnLq, fun t hrt htq => Classical.byContradiction fun hnLt =>
    hmin t htq ⟨hrt, hnLt⟩, hUlen, hUbit⟩

private theorem isAddPow2_setBit {i : ℕ} (M : ViModel.{u} i) {L Mk U : M.Str} {p n : M.Num}
    (hpn : M.lt p n) (hlow : ∀ j : M.Num, M.le j p → ¬ M.bit L j)
    (hMk_len : M.le (M.len Mk) n) (hMk_bit : ∀ j, M.bit Mk j ↔ M.bit L j ∨ j = p) :
    IsAddPow2 M.toL2Interp L Mk p n ∧
      (IsAddPow2 M.toL2Interp L U (M.add p M.one) n → IsAddPow2 M.toL2Interp Mk U p n) := by
  refine ⟨⟨p, M.le_refl p, hpn.1, hlow p (M.le_refl p),
      fun t hpt htp => absurd htp (M.not_lt_of_le hpt),
      M.le_trans hMk_len (M.b8 n M.one), fun j => ?_⟩,
    fun ⟨q, hp1q, hqn, hnLq, hqlow, hUlen, hUbit⟩ => ?_⟩
  · rw [hMk_bit j]
    exact ⟨fun h => h.elim (fun hL' => Or.inr ⟨M.not_le_iff_lt.mp fun hjp => hlow j hjp hL', hL'⟩)
      Or.inl, fun h => h.elim Or.inr (Or.inl ·.2)⟩
  · have hpq : M.lt p q := M.lt_of_lt_of_le (M.lt_succ_self p) hp1q
    refine ⟨q, hpq.1, hqn, fun h => ((hMk_bit q).mp h).elim hnLq (fun e => hpq.2 e.symm),
      fun t hpt htq => (hMk_bit t).mpr ?_, hUlen, fun j => ?_⟩
    · by_cases heq : t = p
      · exact Or.inr heq
      · exact Or.inl (hqlow t (M.succ_le_of_lt ⟨hpt, Ne.symm heq⟩) htq)
    · rw [hUbit j, hMk_bit j]
      refine or_congr_right (and_congr_right fun hqj => ?_)
      have hne : j ≠ p := fun e => M.not_lt_of_le (e ▸ hpq.1) hqj
      simp only [hne, or_false]

private def isAddPow2Formula : BoundedFormula2 [.str, .str, .num, .num] :=
  .bExNum (.add (.var (.there (.there (.there .here)))) .one)
    (.and (.leNum (.var (.there (.there (.there .here)))) (.var .here))
      (.and (.not (.bit (.there (.there .here)) (.var .here)))
        (.and (.bAllNum (.var .here)
            (.imp (.leNum (.var (.there (.there (.there (.there .here))))) (.var .here))
              (.bit (.there (.there (.there .here))) (.var .here))))
          (.bAllNum (.add (.var (.there (.there (.there (.there .here))))) .one)
            (.iff (.bit (.there (.there .here)) (.var .here))
              (.or (.eqNum (.var .here) (.var (.there .here)))
                (.and (.ltNum (.var (.there .here)) (.var .here))
                  (.bit (.there (.there (.there .here))) (.var .here)))))))))

private theorem realize_isAddPow2Formula {i : ℕ} (M : ViModel.{u} i) {L U : M.Str} {r n : M.Num}
    (hL : M.le (M.len L) n) (hU : M.le (M.len U) (M.add n M.one)) :
    isAddPow2Formula.Realize M.toL2Interp
      (ScopedEnv.cons U (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty)))) ↔
      IsAddPow2 M.toL2Interp L U r n := by
  simp only [isAddPow2Formula, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    BoundedFormula2.realize_iff, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
    env_cons_str_here, env_cons_str_there]
  refine ⟨fun ⟨q, hqn1, hrq, hnLq, hqlow, hUeq⟩ =>
      ⟨q, hrq, M.le_of_lt_succ hqn1, hnLq, fun t hrt htq => hqlow t htq hrt, hU, fun j => ?_⟩,
    fun ⟨q, hrq, hqn, hnLq, hqlow, _, hUbit⟩ =>
      ⟨q, (M.b11 q n).mp hqn, hrq, hnLq, fun t htq hrt => hqlow t hrt htq, fun j _ => hUbit j⟩⟩
  by_cases hjn1 : M.lt j (M.add n M.one)
  · exact hUeq j hjn1
  · exact ⟨fun hUj => absurd (M.lt_of_lt_of_le (M.l1 U j hUj) hU) hjn1,
      fun h => h.elim (fun e => absurd (e ▸ hqn1) hjn1)
        fun ⟨_, hLj⟩ => absurd
          (M.lt_of_lt_of_le (M.l1 L j hLj) (M.le_trans hL (M.b8 n M.one))) hjn1⟩

private theorem binSearch_step {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (ρ : Env M.Num M.Str Δ) {Y : M.Str} {k r : M.Num}
    {L U : M.Str} (hk1n : M.le (M.add k M.one) (M.len Y)) (hrk : M.add r k = M.len Y)
    (hlow : ∀ j : M.Num, M.lt j r → ¬ M.bit L j) (hLY : M.strLe L Y)
    (hφL : φ.Realize M.toL2Interp (ScopedEnv.cons L ρ))
    (hadd : IsAddPow2 M.toL2Interp L U r (M.len Y))
    (hUY : M.strLe U Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U ρ)) :
    ∃ p : M.Num, M.add p (M.add k M.one) = M.len Y ∧
      ∃ L' U' : M.Str, M.le (M.len L') (M.len Y) ∧
        M.le (M.len U') (M.add (M.len Y) M.one) ∧
        (∀ j : M.Num, M.lt j p → ¬ M.bit L' j) ∧ M.strLe L' Y ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons L' ρ) ∧ IsAddPow2 M.toL2Interp L' U' p (M.len Y) ∧
        (M.strLe U' Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U' ρ)) := by
  have hLlen : M.le (M.len L) (M.len Y) := M.len_le_of_strLe hLY
  have hUlen : M.le (M.len U) (M.add (M.len Y) M.one) := hadd.choose_spec.2.2.2.2.1
  have hr0 : r ≠ M.zero := fun h => by
    rw [h, M.zero_add] at hrk
    exact M.not_lt_of_le (hrk ▸ hk1n) (M.lt_succ_self k)
  obtain ⟨p, _, hp⟩ := M.b12 hr0
  have hpk1 : M.add p (M.add k M.one) = M.len Y := by rw [M.b4, ← M.succ_add, hp, hrk]
  have hpn : M.lt p (M.len Y) := M.lt_of_lt_of_le (M.lt_succ_self p) (hp.symm ▸ (hrk ▸ M.b8 r k))
  obtain ⟨Mk, hMk_len, hMk_bit⟩ := M.exists_setBit hLlen hpn
  have ⟨haddLMk, haddMkU⟩ := M.isAddPow2_setBit (U := U) hpn
    (fun j hjp => hlow j (hp ▸ (M.b11 j p).mp hjp)) hMk_len hMk_bit
  by_cases hcond : M.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)
  · exact ⟨p, hpk1, Mk, U, hMk_len, hUlen, fun j hjp h => ((hMk_bit j).mp h).elim
      (fun hL' => hlow j (hp ▸ (M.b11 j p).mp hjp.1) hL') (fun e => hjp.2 e),
      hcond.1, hcond.2, haddMkU (hp ▸ hadd), hUY⟩
  · exact ⟨p, hpk1, L, Mk, hLlen, M.le_trans hMk_len (M.b8 (M.len Y) M.one),
      fun j hjp => hlow j (hp ▸ (M.b11 j p).mp hjp.1), hLY, hφL, haddLMk,
      fun hle hφM => hcond ⟨hle, hφM⟩⟩

private def bsRenL {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar (.str :: Δ) s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .there .here
  | _, .there v => .there (.there (.there (.there (.there (.there v)))))

private def bsRenU {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar (.str :: Δ) s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .here
  | _, .there v => .there (.there (.there (.there (.there (.there v)))))

private def bsRenLeLY {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar [.str, .str] s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .there .here
  | _, .there .here => .there (.there (.there (.there (.there .here))))

private def bsRenLeUY {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar [.str, .str] s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .here
  | _, .there .here => .there (.there (.there (.there (.there .here))))

private def bsRenAdd {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar [.str, .str, .num, .num] s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .here
  | _, .there .here => .there .here
  | _, .there (.there .here) => .there (.there .here)
  | _, .there (.there (.there .here)) => .there (.there (.there (.there .here)))

private def binSearchInvFormula {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) :
    BoundedFormula2 (.num :: .num :: .str :: Δ) :=
  .imp (.leNum (.var .here) (.var (.there .here)))
    (.bExNum (.add (.var (.there .here)) .one)
      (.and (.eqNum (.add (.var .here) (.var (.there .here))) (.var (.there (.there .here))))
        (.bExStr (.var (.there (.there .here)))
          (.bExStr (.add (.var (.there (.there (.there .here)))) .one)
            (.and (.bAllNum (.var (.there (.there .here)))
                (.not (.bit (.there (.there .here)) (.var .here))))
              (.and (strLe2.ren bsRenLeLY)
                (.and (φ.ren bsRenL)
                  (.and (isAddPow2Formula.ren bsRenAdd)
                    (.imp (strLe2.ren bsRenLeUY) (.not (φ.ren bsRenU)))))))))))

private theorem binSearchInvFormula_isSigmaB {i : ℕ} {Δ : List Sort2}
    {φ : BoundedFormula2 (.str :: Δ)} (hφ : φ.IsSigmaB i) :
    (binSearchInvFormula φ).IsSigmaB (i + 1) := by
  refine ⟨by trivial, by trivial, ?_⟩
  rw [BoundedFormula2.hasRank_bExStr_succ, BoundedFormula2.hasRank_bExStr_succ]
  exact ⟨by trivial, (strLe2_isSigma0B.ren _).toSigmaB _, (hφ.ren _).mono (Nat.le_succ i),
    ((by trivial : isAddPow2Formula.IsSigma0B).ren _).toSigmaB _, (strLe2_isSigma0B.ren _).toPiB _,
    BoundedFormula2.IsPiB.toSigmaB_succ (hφ.ren _)⟩

private theorem realize_binSearchInvFormula {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (ρ : Env M.Num M.Str Δ) (k n : M.Num) (Y : M.Str) :
    (binSearchInvFormula φ).Realize M.toL2Interp
      (ScopedEnv.cons k (ScopedEnv.cons n (ScopedEnv.cons Y ρ))) ↔
      (M.le k n → ∃ r : M.Num, M.add r k = n ∧
        ∃ L U : M.Str, M.le (M.len L) n ∧ M.le (M.len U) (M.add n M.one) ∧
          (∀ j : M.Num, M.lt j r → ¬ M.bit L j) ∧ M.strLe L Y ∧
          φ.Realize M.toL2Interp (ScopedEnv.cons L ρ) ∧ IsAddPow2 M.toL2Interp L U r n ∧
          (M.strLe U Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U ρ))) := by
  unfold binSearchInvFormula
  simp only [BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there]
  refine imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨r, _, hrk, L, hL, U, hU, hlow, hLY, hφL, hadd, hUY⟩
    rw [realize_ren_eq M.toL2Interp bsRenLeLY _
        (ScopedEnv.cons L (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2] at hLY
    rw [realize_ren_eq M.toL2Interp bsRenLeUY _
        (ScopedEnv.cons U (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2] at hUY
    rw [realize_ren_eq M.toL2Interp bsRenL _ (ScopedEnv.cons L ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)] at hφL
    rw [realize_ren_eq M.toL2Interp bsRenU _ (ScopedEnv.cons U ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)] at hUY
    rw [realize_ren_eq M.toL2Interp bsRenAdd _
        (ScopedEnv.cons U (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty))))
        (fun v => by rcases v with _ | _ | _ | _ | u <;> first | rfl | cases u),
      M.realize_isAddPow2Formula hL hU] at hadd
    exact ⟨r, hrk, L, U, hL, hU, hlow, hLY, hφL, hadd, hUY⟩
  · rintro ⟨r, hrk, L, U, hL, hU, hlow, hLY, hφL, hadd, hUY⟩
    refine ⟨r, (M.b11 r n).mp (hrk ▸ M.b8 r k), hrk, L, hL, U, hU, hlow, ?_, ?_, ?_, ?_⟩
    · rwa [realize_ren_eq M.toL2Interp bsRenLeLY _
        (ScopedEnv.cons L (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2]
    · rwa [realize_ren_eq M.toL2Interp bsRenL _ (ScopedEnv.cons L ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)]
    · rwa [realize_ren_eq M.toL2Interp bsRenAdd _
        (ScopedEnv.cons U (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty))))
        (fun v => by rcases v with _ | _ | _ | _ | u <;> first | rfl | cases u),
        M.realize_isAddPow2Formula hL hU]
    · rwa [realize_ren_eq M.toL2Interp bsRenLeUY _
        (ScopedEnv.cons U (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2,
        realize_ren_eq M.toL2Interp bsRenU _ (ScopedEnv.cons U ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)]

/-- `Σᵢᴮ-SIND` holds in every `V^{i+1}` model via binary search using `Σᵢ₊₁ᴮ-IND`. -/
theorem sigmaIB_sind {i : ℕ} (M : ViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ) (Y : M.Str)
    (hbase : ∀ E : M.Str, M.len E = M.zero → φ.Realize M.toL2Interp (ScopedEnv.cons E ρ))
    (hstep : ∀ X X' : M.Str, M.strLt X Y → M.IsStrSucc X X' →
      φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) → φ.Realize M.toL2Interp (ScopedEnv.cons X' ρ)) :
    φ.Realize M.toL2Interp (ScopedEnv.cons Y ρ) := by
  by_contra hnY
  let n := M.len Y
  let ρnY : Env M.Num M.Str (.num :: .str :: Δ) := ScopedEnv.cons n (ScopedEnv.cons Y ρ)
  have hfin := (M.realize_binSearchInvFormula φ ρ n n Y).mp
    (M.sigmaIB_ind (binSearchInvFormula φ) (binSearchInvFormula_isSigmaB hφ) ρnY ?_ ?_ n)
    (M.le_refl n)
  · obtain ⟨r, hrn, L, U, _, _, _, hLY, hφL, hadd, hUY⟩ := hfin
    have hr0 : r = M.zero :=
      M.add_left_cancel ((M.add_comm n r).trans (hrn.trans (M.b3 n).symm))
    have hsucc := M.isAddPow2_zero_isStrSucc (hr0 ▸ hadd)
    have hLltY : M.strLt L Y := hLY.resolve_left fun e => hnY (e ▸ hφL)
    exact hUY (hsucc.2 Y hLltY) (hstep L U hLltY hsucc hφL)
  · refine (M.realize_binSearchInvFormula φ ρ M.zero n Y).mpr fun _ => ?_
    obtain ⟨E, hElen, hEbit⟩ := M.exists_emptyStr
    obtain ⟨U, hadd⟩ := M.exists_isAddPow2 (hElen.symm ▸ M.b9 n) (M.le_refl n)
    refine ⟨n, M.b3 n, E, U, hElen.symm ▸ M.b9 n, hadd.choose_spec.2.2.2.2.1,
      fun j _ => hEbit j, M.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ => hEbit m hEm,
      hbase E hElen, hadd, fun hUY _ => ?_⟩
    rcases hadd with ⟨q, hnq, hqn, _, _, _, hUbit⟩
    exact M.not_lt_of_le (M.len_le_of_strLe hUY)
      (M.l1 U n ((hUbit n).mpr (Or.inl (M.b7 q n hqn hnq).symm)))
  · intro k ih
    refine (M.realize_binSearchInvFormula φ ρ (M.add k M.one) n Y).mpr fun hk1n => ?_
    obtain ⟨r, hrk, L, U, _, _, hlow, hLY, hφL, hadd, hUY⟩ :=
      (M.realize_binSearchInvFormula φ ρ k n Y).mp ih (M.le_trans (M.b8 k M.one) hk1n)
    exact M.binSearch_step φ ρ hk1n hrk hlow hLY hφL hadd hUY

/-- `V^{i+1} ⊢ TV^i` (every `V^{i+1}` model is a `TV^i` model). -/
@[expose] def toTViModel {i : ℕ} (M : ViModel.{u} (i + 1)) : TViModel.{u} i where
  toViModel := M.toV0Model
  sind := M.sigmaIB_sind

end ViModel

/-! ### 2. Derived Principles in `TV^i` (`IND`, `SMAX`, `SMIN`, `BIT-REC`) and `V^i ≤ TV^i` -/

namespace TViModel

/-- Restrict a `TV^j` model to `TV^i` whenever `i ≤ j`. -/
@[expose] def toTViModelLe {i j : ℕ} (hij : i ≤ j) (M : TViModel.{u} j) : TViModel.{u} i where
  toViModel := M.toViModel
  sind φ hφ := M.sind φ (hφ.mono hij)

/-- `Σᵢᴮ-IND` holds in every `TV^i` model for all `i ≥ 0` ([CookNguyen2010], §8C Lemma 8.37). -/
theorem sigmaIB_ind {i : ℕ} (M : TViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ)
    (h0 : φ.Realize M.toL2Interp (ScopedEnv.cons M.zero ρ))
    (hstep : ∀ x : M.Num, φ.Realize M.toL2Interp (ScopedEnv.cons x ρ) →
      φ.Realize M.toL2Interp (ScopedEnv.cons (M.add x M.one) ρ))
    (y : M.Num) : φ.Realize M.toL2Interp (ScopedEnv.cons y ρ) := by
  obtain ⟨Y, hYlen, hYbit⟩ := M.exists_fullStr y
  have hYeq : M.len Y = y := by
    refine M.b7 _ _ hYlen (M.not_lt_iff_le.mp fun hlt => ?_)
    have hy0 : y ≠ M.zero := fun h => M.not_lt_zero (M.len Y) (h ▸ hlt)
    obtain ⟨p, _, hp⟩ := M.b12 hy0
    exact M.not_lt_of_le (M.le_of_lt_succ (hp.symm ▸ hlt))
      (M.l1 Y p ((hYbit p).mpr (hp ▸ M.lt_succ_self p)))
  let r : ∀ {s : Sort2}, ScopedVar (.num :: Δ) s → ScopedVar (.num :: .str :: Δ) s
    | _, .here => .here
    | _, .there v => .there (.there v)
  let ψ : BoundedFormula2 (.str :: Δ) :=
    .bExNum (.add (.len .here) .one) (.and (.eqNum (.var .here) (.len (.there .here))) (φ.ren r))
  have hreal : ∀ X : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons X ρ) ↔
      φ.Realize M.toL2Interp (ScopedEnv.cons (M.len X) ρ) := fun X => by
    simp only [ψ, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_str_here]
    refine ⟨fun ⟨z, _, hz, hφz⟩ => ?_, fun h => ⟨M.len X, M.lt_succ_self _, rfl, ?_⟩⟩
    · rw [realize_ren_eq M.toL2Interp r φ (ScopedEnv.cons z ρ) (fun v => by cases v <;> rfl)] at hφz
      exact hz ▸ hφz
    · rwa [realize_ren_eq M.toL2Interp r φ (ScopedEnv.cons (M.len X) ρ)
        (fun v => by cases v <;> rfl)]
  have hres := M.sind ψ ⟨by trivial, hφ.ren r⟩ ρ Y (fun E hE => (hreal E).mpr (hE ▸ h0))
    (fun X X' _ hsucc ih => by
      have hX := (hreal X).mp ih
      refine (hreal X').mpr ?_
      obtain ⟨U, hadd⟩ := M.exists_isAddPow2 (M.le_refl (M.len X)) (M.b9 (M.len X))
      have hUeq : U = X' := M.strLe_antisymm ((M.isAddPow2_zero_isStrSucc hadd).2 X' hsucc.1)
        (hsucc.2 U (M.isAddPow2_zero_isStrSucc hadd).1)
      subst hUeq
      have hle1 : M.le (M.len U) (M.add (M.len X) M.one) := hadd.choose_spec.2.2.2.2.1
      have hge : M.le (M.len X) (M.len U) := M.len_le_of_strLe (Or.inr hsucc.1)
      by_cases heq : M.len U = M.add (M.len X) M.one
      · exact heq ▸ hstep (M.len X) hX
      · exact M.b7 _ _ (M.le_of_lt_succ ⟨hle1, heq⟩) hge ▸ hX)
  exact hYeq ▸ (hreal Y).mp hres

/-- `Σᵢ₊₁ᴮ-SMAX` holds in every `TV^{i+1}` model ([CookNguyen2010], §8C Theorem 8.42 for `i ≥ 1`):
every `Σᵢ₊₁ᴮ` predicate realized at some `Z₀ ≤ Y` has a greatest witness `≤ Y` under `strLe`. -/
theorem sigmaIB_smax {i : ℕ} (M : TViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env M.Num M.Str Δ)
    {Y Z₀ : M.Str} (hZ₀ : M.strLe Z₀ Y)
    (h : φ.Realize M.toL2Interp (ScopedEnv.cons Z₀ ρ)) :
    ∃ X : M.Str, M.strLe X Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) ∧
      ∀ Z : M.Str, M.strLt X Z → M.strLe Z Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons Z ρ) := by
  by_contra hno
  let rXY : ∀ {s : Sort2}, ScopedVar [.str, .str] s → ScopedVar (.str :: .str :: Δ) s
    | _, .here => .here
    | _, .there .here => .there .here
  let rXU : ∀ {s : Sort2}, ScopedVar [.str, .str] s → ScopedVar (.str :: .str :: .str :: Δ) s
    | _, .here => .there .here
    | _, .there .here => .here
  let rUY : ∀ {s : Sort2}, ScopedVar [.str, .str] s → ScopedVar (.str :: .str :: .str :: Δ) s
    | _, .here => .here
    | _, .there .here => .there (.there .here)
  let ψ : BoundedFormula2 (.str :: .str :: Δ) :=
    .imp (ViModel.strLe2.ren rXY)
      (.bExStr (.len (.there .here))
        (.and (ViModel.strLe2.ren rXU) (.and (ViModel.strLe2.ren rUY) (φ.ren skip2Ren))))
  have hψ : ψ.IsSigmaB (i + 1) := by
    refine ⟨(ViModel.strLe2_isSigma0B.ren rXY).toPiB _, ?_⟩
    rw [BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨(ViModel.strLe2_isSigma0B.ren rXU).toSigmaB _,
      (ViModel.strLe2_isSigma0B.ren rUY).toSigmaB _, hφ.ren skip2Ren⟩
  let ρY : Env M.Num M.Str (.str :: Δ) := ScopedEnv.cons Y ρ
  have hreal : ∀ X : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons X ρY) ↔
      (M.strLe X Y → ∃ U : M.Str, M.le (M.len U) (M.len Y) ∧ M.strLe X U ∧ M.strLe U Y ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons U ρ)) := fun X => by
    simp only [ψ, ρY, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_str_there,
      env_cons_str_here]
    rw [realize_ren_eq M.toL2Interp rXY _ (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u),
      M.toViModel.realize_strLe2]
    refine imp_congr_right fun _ => exists_congr fun U => and_congr_right fun _ => ?_
    rw [realize_ren_eq M.toL2Interp rXU _ (ScopedEnv.cons X (ScopedEnv.cons U ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u),
      realize_ren_eq M.toL2Interp rUY _ (ScopedEnv.cons U (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u),
      realize_ren_eq M.toL2Interp skip2Ren φ (ScopedEnv.cons U ρ) (fun v => by cases v <;> rfl),
      M.toViModel.realize_strLe2, M.toViModel.realize_strLe2]
  have hYsat := (hreal Y).mp (M.sind ψ hψ ρY Y ?_ ?_) (M.strLe_refl Y)
  · obtain ⟨U, _, hYU, hUY, hφU⟩ := hYsat
    exact hno ⟨Y, M.strLe_refl Y, M.strLe_antisymm hUY hYU ▸ hφU, fun Z hYZ hZY _ =>
      M.strLt_asymm hYZ (hZY.elim (fun e => absurd (e ▸ hYZ) (M.strLt_irrefl Y)) id)⟩
  · intro E hE
    refine (hreal E).mpr fun _ => ⟨Z₀, M.len_le_of_strLe hZ₀,
      M.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ => M.not_lt_zero m (hE ▸ M.l1 E m hEm), hZ₀, h⟩
  · intro X X' hXY hsucc ih
    refine (hreal X').mpr fun _ => ?_
    obtain ⟨U, hUlen, hXU, hUY, hφU⟩ := (hreal X).mp ih (Or.inr hXY)
    rcases hXU with rfl | hXltU
    · have hgt : ∃ V : M.Str, M.strLt X V ∧ M.strLe V Y ∧
          φ.Realize M.toL2Interp (ScopedEnv.cons V ρ) := by
        by_contra hall
        exact hno ⟨X, Or.inr hXY, hφU, fun Z hXZ hZY hφZ => hall ⟨Z, hXZ, hZY, hφZ⟩⟩
      obtain ⟨V, hXV, hVY, hφV⟩ := hgt
      exact ⟨V, M.len_le_of_strLe hVY, hsucc.2 V hXV, hVY, hφV⟩
    · exact ⟨U, hUlen, hsucc.2 U hXltU, hUY, hφU⟩

/-- `Σᵢ₊₁ᴮ-SMIN` holds in every `TV^{i+1}` model ([CookNguyen2010], §8C Theorem 8.42 for `i ≥ 1`),
derived from `Σᵢ₊₁ᴮ-SMAX` via bounded bitwise complementation below `|Y|`. -/
theorem sigmaIB_smin {i : ℕ} (M : TViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env M.Num M.Str Δ)
    {Y : M.Str} (hY : φ.Realize M.toL2Interp (ScopedEnv.cons Y ρ)) :
    ∃ X : M.Str, M.strLe X Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) ∧
      ∀ Z : M.Str, M.strLt Z X → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons Z ρ) := by
  let n := M.len Y
  obtain ⟨F, hFlen, hFbit⟩ := M.exists_fullStr n
  let ψ : BoundedFormula2 (.str :: .num :: Δ) :=
    .bExStr (.var (.there .here))
      (.and (.bAllNum (.var (.there (.there .here)))
          (.iff (.bit (.there .here) (.var .here))
            (.not (.bit (.there (.there .here)) (.var .here)))))
        (φ.ren skip2Ren))
  have hψ : ψ.IsSigmaB (i + 1) := by
    change ψ.hasRank true (i + 1)
    rw [BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨by trivial, hφ.ren skip2Ren⟩
  let ρn : Env M.Num M.Str (.num :: Δ) := ScopedEnv.cons n ρ
  have hreal : ∀ W : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons W ρn) ↔
      ∃ U : M.Str, M.le (M.len U) n ∧ (∀ j, M.lt j n → (M.bit U j ↔ ¬ M.bit W j)) ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons U ρ) := fun W => by
    simp only [ψ, ρn, BoundedFormula2.Realize, BoundedFormula2.realize_iff, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there]
    exact exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ =>
      realize_ren_eq M.toL2Interp skip2Ren φ (ScopedEnv.cons U ρ) fun v => by cases v <;> rfl
  obtain ⟨WY, hWYlen, hWYbit⟩ := M.exists_bitFlip Y n
  have hWY_sat : ψ.Realize M.toL2Interp (ScopedEnv.cons WY ρn) :=
    (hreal WY).mpr ⟨Y, M.le_refl n, fun j hj => by rw [hWYbit j hj, not_not], hY⟩
  obtain ⟨Wstar, hWleF, hWsat, hWmax⟩ :=
    M.sigmaIB_smax ψ hψ ρn (M.strLe_fullStr_of_len_le hWYlen hFbit) hWY_sat
  obtain ⟨X, hXlen, hXbit, hφX⟩ := (hreal Wstar).mp hWsat
  have hWlen : M.le (M.len Wstar) n := M.le_trans (M.len_le_of_strLe hWleF) hFlen
  have hXY : M.strLe X Y := M.strLe_iff_not_strLt.mpr fun hYX =>
    hWmax WY (M.strLt_bitFlip hXlen hWlen hWYbit
      (fun j hj => by rw [hXbit j hj, not_not]) hYX)
      (M.strLe_fullStr_of_len_le hWYlen hFbit) hWY_sat
  refine ⟨X, hXY, hφX, fun Z hZX hφZ => ?_⟩
  have hZlen : M.le (M.len Z) n := M.le_trans (M.len_le_of_strLe (Or.inr hZX)) hXlen
  obtain ⟨WZ, hWZlen, hWZbit⟩ := M.exists_bitFlip Z n
  exact hWmax WZ (M.strLt_bitFlip hXlen hWlen hWZbit
    (fun j hj => by rw [hXbit j hj, not_not]) hZX)
    (M.strLe_fullStr_of_len_le hWZlen hFbit)
    ((hreal WZ).mpr ⟨Z, hZlen, fun j hj => by rw [hWZbit j hj, not_not], hφZ⟩)

private theorem exists_revIdx (M : V0Model.{u}) {b y : M.Num} (hby : M.lt b y) :
    ∃ a : M.Num, M.lt a y ∧ M.add (M.add a b) M.one = y := by
  obtain ⟨a, ha⟩ := M.exists_add_eq_of_le (M.succ_le_of_lt hby)
  have hab : M.add (M.add a b) M.one = y := (M.b4 a b).symm.trans ha
  refine ⟨a, M.lt_of_lt_of_le (M.lt_succ_self a) ?_, hab⟩
  rw [← hab, M.add_assoc, M.add_comm b M.one, ← M.add_assoc]
  exact M.b8 (M.add a M.one) b

private theorem revIdx_lt_of_lt (M : V0Model.{u}) {a j r s : M.Num}
    (heq : M.add (M.add s r) M.one = M.add (M.add a j) M.one) (hrj : M.lt r j) : M.lt a s :=
  M.not_le_iff_lt.mp fun hsa =>
    M.not_lt_of_le (M.b2 _ _ heq ▸ M.add_le_add hsa (M.le_refl r)) (M.add_lt_add_left hrj a)

private theorem exists_revStr (M : V0Model.{u}) (W : M.Str) (y : M.Num) :
    ∃ Z : M.Str, M.le (M.len Z) y ∧
      ∀ a b : M.Num, M.lt a y → M.lt b y → M.add (M.add a b) M.one = y →
        (M.bit Z b ↔ M.bit W a) := by
  let revF : BoundedFormula2 [.num, .num, .str] :=
    .bExNum (.var (.there .here))
      (.and (.eqNum (.add (.add (.var .here) (.var (.there .here))) .one)
          (.var (.there (.there .here))))
        (.bit (.there (.there (.there .here))) (.var .here)))
  obtain ⟨Z, hZlen, hZbit⟩ := M.comp revF (by trivial)
    (ScopedEnv.cons y (ScopedEnv.cons W ScopedEnv.empty)) y
  refine ⟨Z, hZlen, fun a b hay hby hab => ?_⟩
  rw [hZbit b]
  change M.lt b y ∧ (∃ a', M.lt a' y ∧ M.add (M.add a' b) M.one = y ∧ M.bit W a') ↔ _
  refine ⟨fun ⟨_, a', _, ha'b, hWa'⟩ => ?_, fun hWa => ⟨hby, a, hay, hab, hWa⟩⟩
  have heq : a' = a := M.add_right_cancel (M.b2 _ _ (ha'b.trans hab.symm))
  exact heq ▸ hWa'

private def bitRecRen {Δ : List Sort2} :
    ∀ {s : Sort2}, ScopedVar (.num :: .str :: Δ) s →
      ScopedVar (.str :: .num :: .num :: .str :: .num :: Δ) s
  | _, .here => .there .here
  | _, .there .here => .here
  | _, .there (.there v) => .there (.there (.there (.there (.there v))))

private def bitRecValidFormula {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ)) :
    BoundedFormula2 (.str :: .num :: Δ) :=
  let revEq : BoundedFormula2 (.str :: .num :: .num :: .str :: .num :: Δ) :=
    .bAllNum (.var (.there .here))
      (.bAllNum (.var (.there (.there (.there (.there (.there .here))))))
        (.imp (.eqNum (.add (.add (.var .here) (.var (.there .here))) .one)
            (.var (.there (.there (.there (.there (.there (.there .here))))))))
          (.iff (.bit (.there (.there .here)) (.var (.there .here)))
            (.bit (.there (.there (.there (.there (.there .here))))) (.var .here)))))
  .bAllNum (.var (.there .here))
    (.bAllNum (.var (.there (.there .here)))
      (.imp (.eqNum (.add (.add (.var (.there .here)) (.var .here)) .one)
          (.var (.there (.there (.there .here)))))
        (.imp (.bit (.there (.there .here)) (.var (.there .here)))
          (.bExStr (.var .here) (.and revEq (φ.ren bitRecRen))))))

private theorem realize_bitRecValidFormula (I : L2Interp.{u}) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) (ρ : Env I.Num I.Str Δ) (W : I.Str) (y : I.Num) :
    (bitRecValidFormula φ).Realize I (ScopedEnv.cons W (ScopedEnv.cons y ρ)) ↔
      ∀ a : I.Num, I.lt a y → ∀ b : I.Num, I.lt b y → I.add (I.add a b) I.one = y → I.bit W a →
        ∃ P : I.Str, I.le (I.len P) b ∧
          (∀ r : I.Num, I.lt r b → ∀ s : I.Num, I.lt s y → I.add (I.add s r) I.one = y →
            (I.bit P r ↔ I.bit W s)) ∧
          φ.Realize I (ScopedEnv.cons b (ScopedEnv.cons P ρ)) := by
  unfold bitRecValidFormula
  simp only [BoundedFormula2.Realize, BoundedFormula2.realize_iff, L2NumTerm.eval2,
    env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there]
  exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun b =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    exists_congr fun P => and_congr_right fun _ => and_congr_right fun _ =>
      realize_ren_eq I bitRecRen φ (ScopedEnv.cons b (ScopedEnv.cons P ρ))
        fun {s} v => by rcases v with _ | _ | u <;> first | rfl | cases s <;> rfl

/-- `Σ₀ᴮ-BIT-REC` holds in every `TV^{i+1}` model (`i ≥ 1`): every `Σ₀ᴮ` bit-recursion predicate
defines a string `Z` of length `≤ y` whose bit `j < y` satisfies `Z(j) ↔ φ(j, Z^{< j})`.

Note on [CookNguyen2010] 2008 draft numbering: §8C.2 Definition 8.51 and Theorem 8.52 state
`Σ₀ᴮ-BIT-REC` for `TV^0` via draft Theorem 8.42, whose `i = 0` SMAX step uses a `Σ₁ᴮ` witness
formula; this theorem proves the sound `TV^{i+1}` (`i ≥ 1`) version, while `VPVModel.sigma0B_bitRec`
proves `Σ₀ᴮ-BIT-REC` directly in `VPVModel`. -/
theorem sigma0B_bitRec {i : ℕ} (M : TViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ)
    (y : M.Num) :
    ∃ Z : M.Str, M.le (M.len Z) y ∧
      ∀ j : M.Num, M.lt j y →
        ∀ P : M.Str, M.le (M.len P) j → (∀ r : M.Num, M.lt r j → (M.bit P r ↔ M.bit Z r)) →
          (M.bit Z j ↔ φ.Realize M.toL2Interp (ScopedEnv.cons j (ScopedEnv.cons P ρ))) := by
  obtain ⟨F, hFlen, hFbit⟩ := M.exists_fullStr y
  obtain ⟨E, hElen, hEbit⟩ := M.exists_emptyStr
  have hvalid_sig : (bitRecValidFormula φ).IsSigmaB (i + 1) := by
    refine ⟨by trivial, by trivial, ?_⟩
    rw [BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨(by trivial : BoundedFormula2.IsSigma0B _).toSigmaB _, (hφ.ren _).toSigmaB _⟩
  obtain ⟨W, hWleF, hWsat, hWmax⟩ := M.sigmaIB_smax (bitRecValidFormula φ) hvalid_sig
    (ScopedEnv.cons y ρ) (M.strLe_fullStr_of_len_le (hElen.symm ▸ M.b9 y) hFbit)
    ((realize_bitRecValidFormula M.toL2Interp φ ρ E y).mpr
      fun a _ _ _ _ hEa => absurd hEa (hEbit a))
  have hWlen : M.le (M.len W) y := M.le_trans (M.len_le_of_strLe hWleF) hFlen
  obtain ⟨Z, hZlen, hZrev⟩ := exists_revStr M.toViModel W y
  refine ⟨Z, hZlen, fun j hjy P hPlen hPbit => ?_⟩
  obtain ⟨a, hay, haj⟩ := exists_revIdx M.toViModel hjy
  rw [hZrev a j hay hjy haj]
  refine ⟨fun hWa => ?_, fun hφP => ?_⟩
  · obtain ⟨P', hP'len, hP'rev, hφP'⟩ :=
      (realize_bitRecValidFormula M.toL2Interp φ ρ W y).mp hWsat a hay j hjy haj hWa
    have hPP' : P' = P := M.str_ext fun r => by
      by_cases hrj : M.lt r j
      · obtain ⟨s, hsy, hsr⟩ := exists_revIdx M.toViModel (M.lt_trans hrj hjy)
        rw [hP'rev r hrj s hsy hsr, ← hZrev s r hsy (M.lt_trans hrj hjy) hsr, hPbit r hrj]
      · exact ⟨fun h => absurd (M.lt_of_lt_of_le (M.l1 P' r h) hP'len) hrj,
          fun h => absurd (M.lt_of_lt_of_le (M.l1 P r h) hPlen) hrj⟩
    exact hPP' ▸ hφP'
  · by_contra hnWa
    obtain ⟨W', hW'len, hW'b⟩ := M.exists_tailSetBit hWlen hay
    have hWW' : M.strLt W W' := ⟨a, hnWa, (hW'b a).mpr (Or.inl rfl), fun t hat => by
      rw [hW'b t]
      simp only [Ne.symm hat.2, hat, false_or, true_and]⟩
    refine hWmax W' hWW' (M.strLe_fullStr_of_len_le hW'len hFbit)
      ((realize_bitRecValidFormula M.toL2Interp φ ρ W' y).mpr fun a' ha'y b' hb'y ha'b' hW'a' => ?_)
    rcases (hW'b a').mp hW'a' with rfl | ⟨haa', hWa'⟩
    · have hb'j : b' = j := M.add_left_cancel (M.b2 _ _ (ha'b'.trans haj.symm))
      subst hb'j
      refine ⟨P, hPlen, fun r hrj s hsy hsr => ?_, hφP⟩
      have has := revIdx_lt_of_lt M.toViModel (hsr.trans haj.symm) hrj
      rw [hW'b s]
      simp only [Ne.symm has.2, has, false_or, true_and]
      rw [hPbit r hrj, hZrev s r hsy (M.lt_trans hrj hjy) hsr]
    · obtain ⟨P', hP'len, hP'rev, hφP'⟩ :=
        (realize_bitRecValidFormula M.toL2Interp φ ρ W y).mp hWsat a' ha'y b' hb'y ha'b' hWa'
      refine ⟨P', hP'len, fun r hrb' s hsy hsr => ?_, hφP'⟩
      have has := M.lt_trans haa' (revIdx_lt_of_lt M.toViModel (hsr.trans ha'b'.symm) hrb')
      rw [hW'b s]
      simp only [Ne.symm has.2, has, false_or, true_and]
      exact hP'rev r hrb' s hsy hsr

/-- `Σᵢ₊₁ᴮ-COMP` holds in every `TV^{i+1}` model via `Σᵢ₊₁ᴮ-SMAX`. -/
theorem sigmaIB_comp {i : ℕ} (M : TViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env M.Num M.Str Δ)
    (y : M.Num) :
    ∃ X : M.Str, M.le (M.len X) y ∧
      ∀ z : M.Num, M.bit X z ↔ M.lt z y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := by
  obtain ⟨F, hFlen, hFbit⟩ := M.exists_fullStr y
  let ψ : BoundedFormula2 (.str :: .num :: Δ) :=
    .bAllNum (.var (.there .here)) (.imp (.bit (.there .here) (.var .here)) (φ.ren skip2Ren))
  let ρy : Env M.Num M.Str (.num :: Δ) := ScopedEnv.cons y ρ
  have hreal : ∀ X : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons X ρy) ↔
      ∀ z : M.Num, M.lt z y → M.bit X z →
        φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := fun X => by
    simp only [ψ, ρy, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here,
      env_cons_num_there, env_cons_str_here, env_cons_str_there]
    exact forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ =>
      realize_ren_eq M.toL2Interp skip2Ren φ (ScopedEnv.cons z ρ) fun v => by cases v <;> rfl
  obtain ⟨E, hElen, hEbit⟩ := M.exists_emptyStr
  obtain ⟨X, hXleF, hXsat, hXmax⟩ := M.sigmaIB_smax ψ ⟨by trivial, hφ.ren skip2Ren⟩ ρy
    (M.strLe_fullStr_of_len_le (hElen.symm ▸ M.b9 y) hFbit)
    ((hreal E).mpr fun z _ h => absurd h (hEbit z))
  have hXlen : M.le (M.len X) y := M.le_trans (M.len_le_of_strLe hXleF) hFlen
  refine ⟨X, hXlen, fun z => ⟨fun hXz =>
    ⟨M.lt_of_lt_of_le (M.l1 X z hXz) hXlen, (hreal X).mp hXsat z
      (M.lt_of_lt_of_le (M.l1 X z hXz) hXlen) hXz⟩, fun ⟨hzy, hφz⟩ => ?_⟩⟩
  by_contra hnXz
  obtain ⟨X', hX'len, hX'b⟩ := M.exists_setBit hXlen hzy
  have hXX' : M.strLt X X' := ⟨z, hnXz, (hX'b z).mpr (Or.inr rfl), fun t hzt => by
    rw [hX'b t]
    simp only [Ne.symm hzt.2, or_false]⟩
  exact hXmax X' hXX' (M.strLe_fullStr_of_len_le hX'len hFbit) ((hreal X').mpr fun t hty h =>
    ((hX'b t).mp h).elim ((hreal X).mp hXsat t hty) (· ▸ hφz))

/-- `TV^i ⊢ V^i` for all `i : ℕ` (every `TV^i` model is a `V^i` model). -/
@[expose] def toVi : {i : ℕ} → TViModel.{u} i → ViModel.{u} i
  | 0, M => M.toViModel
  | _ + 1, M =>
    { toTwoBasicModel := M.toTwoBasicModel
      comp := M.sigmaIB_comp }

/-- `TViModel.toVi` preserves the underlying `TwoBasicModel`. -/
@[simp, scoped grind =]
theorem toVi_toTwoBasicModel {i : ℕ} (M : TViModel.{u} i) :
    M.toVi.toTwoBasicModel = M.toTwoBasicModel := by
  cases i <;> rfl

end TViModel

/-! ### 3. Bridges from `VPVModel` (`Σ₀ᴮ-BIT-REC`, `TV^0 ≤ VPV`) -/

namespace VPVModel

variable (M : VPVModel.{u})

private def renTermEnv : {Δ Γ : List Sort2} →
    (∀ {s : Sort2}, ScopedVar Δ s → ScopedVar Γ s) → TermEnv Γ Δ
  | [], _, _ => .nil
  | .num :: _, _, r => .consNum (.var (r .here)) (renTermEnv fun v => r (.there v))
  | .str :: _, _, r => .consStr (.svar (r .here)) (renTermEnv fun v => r (.there v))

private theorem eval_renTermEnv {Δ Γ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Δ s → ScopedVar Γ s) (ρ : Env M.Num M.Str Γ) :
    (renTermEnv r).eval M.toLFPInterp ρ = ⟨fun v => ρ (r v)⟩ := by
  induction Δ with
  | nil =>
    ext s v
    cases v
  | cons t Δ ih =>
    cases t <;> {
      ext s v
      cases v with
      | here => rfl
      | there w =>
        simp only [renTermEnv, TermEnv.eval, ih (fun u => r (.there u))]
        rfl
    }

private theorem eval_renTermEnv_eq {Δ Γ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Δ s → ScopedVar Γ s) {ρ₁ : Env M.Num M.Str Γ}
    (ρ₂ : Env M.Num M.Str Δ) (h : ∀ {s : Sort2} (v : ScopedVar Δ s), ρ₁ (r v) = ρ₂ v) :
    (renTermEnv r).eval M.toLFPInterp ρ₁ = ρ₂ := by
  rw [M.eval_renTermEnv r ρ₁]
  ext s v
  exact h v

private theorem eval_renTermEnv_id {Γ : List Sort2} (ρ : Env M.Num M.Str Γ) :
    (renTermEnv id).eval M.toLFPInterp ρ = ρ :=
  M.eval_renTermEnv_eq id ρ fun _ => rfl

private def evalSigma0BOpen {Γ Δ' : List Sort2} (φ : BoundedFormula2 Δ') (hφ : φ.IsSigma0B)
    (args : TermEnv Γ Δ') : OpenFormula Γ :=
  .bit (.compStr .one (((φ.ren fun v => .there v).toSigma0B (hφ.ren _)).toOpen) args) .zero

private theorem realize_evalSigma0BOpen {Γ Δ' : List Sort2} (φ : BoundedFormula2 Δ')
    (hφ : φ.IsSigma0B) (args : TermEnv Γ Δ') (ρ : Env M.Num M.Str Γ) :
    (evalSigma0BOpen φ hφ args).Realize M.toLFPInterp ρ ↔
      φ.Realize M.toL2Interp (args.eval M.toLFPInterp ρ) := by
  simp only [evalSigma0BOpen, OpenFormula.Realize, LFPStrTerm.eval, LFPNumTerm.eval,
    L2NumTerm.eval, M.compStr_bit, M.realize_toOpen, BoundedFormula2.realize_toSigma0B]
  change M.lt M.zero M.one ∧
    (φ.ren fun v => .there v).Realize M.toL2Interp
      (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) M.zero
        (args.eval M.toLFPInterp ρ)) ↔ _
  rw [realize_ren_eq M.toL2Interp (fun v => .there v) φ (args.eval M.toLFPInterp ρ) fun _ => rfl]
  exact and_iff_right M.toV0Model.zero_lt_one

private def bitRecStepTerm {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ))
    (hφ : φ.IsSigma0B) : LFPStrTerm (.num :: .str :: Δ) :=
  .compStr (.add (.var .here) .one)
    (.or (.and (.and (.leNum (.var .here) (.var (.there .here)))
          (.not (.eqNum (.var .here) (.var (.there .here)))))
        (.bit (.svar (.there (.there .here))) (.var .here)))
      (.and (.eqNum (.var .here) (.var (.there .here)))
        (evalSigma0BOpen φ hφ (renTermEnv fun v => .there v))))
    (renTermEnv id)

private theorem bitRec_step_and_len {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) :
    let G : LFPStrTerm Δ := .compStr .zero (.not (.eqNum .zero .zero)) .nil
    let H := bitRecStepTerm φ hφ
    let tBound : L2NumTerm (.num :: Δ) := .add (.var .here) .one
    let F : M.Num → M.Str := fun k => M.limRecVal G H tBound k ρ
    (∀ k : M.Num, M.le (M.len (F k)) k) ∧
    (∀ k j : M.Num, M.bit (F (M.add k M.one)) j ↔
      (M.lt j k ∧ M.bit (F k) j) ∨
        (j = k ∧ φ.Realize M.toL2Interp (ScopedEnv.cons k (ScopedEnv.cons (F k) ρ)))) := by
  intro G H tBound F
  refine ⟨fun k => ?_, fun k j => ?_⟩
  · by_cases hk0 : k = M.zero
    · subst hk0
      dsimp only [F]
      rw [M.limRec_zero]
      exact M.compStr_len_le .zero _ ScopedEnv.empty
    · obtain ⟨p, _, hp⟩ := M.b12 hk0
      exact hp ▸ M.limRec_succ_len_le G H tBound p ρ
  · change M.bit (M.limRecVal G H tBound (M.add k M.one) ρ) j ↔ _
    rw [M.limRec_succ]
    change M.lt j (M.add k M.one) ∧
      M.bit ((bitRecStepTerm φ hφ).eval M.toLFPInterp
        (ScopedEnv.cons k (ScopedEnv.cons (F k) ρ))) j ↔ _
    have hthere : (renTermEnv fun v => .there v).eval M.toLFPInterp
        (ScopedEnv.cons j (ScopedEnv.cons k (ScopedEnv.cons (F k) ρ)) :
          Env M.Num M.Str (.num :: .num :: .str :: Δ)) =
        (ScopedEnv.cons k (ScopedEnv.cons (F k) ρ) : Env M.Num M.Str (.num :: .str :: Δ)) :=
      M.eval_renTermEnv_eq _ _ fun _ => rfl
    unfold bitRecStepTerm
    simp only [L2NumTerm.eval, LFPStrTerm.eval, M.eval_renTermEnv_id, M.compStr_bit,
      OpenFormula.Realize, M.realize_evalSigma0BOpen, LFPNumTerm.eval, env_cons_num_here,
      env_cons_num_there, env_cons_str_here, hthere]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h =>
      have hj : M.lt j (M.add k M.one) := h.elim
        (fun ⟨hjk, _⟩ => M.toV0Model.lt_of_lt_of_le hjk (M.b8 k M.one))
        (fun ⟨e, _⟩ => e ▸ M.toV0Model.lt_succ_self k)
      ⟨hj, hj, h⟩⟩

private theorem bitRec_stab {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) {a k r : M.Num} (hra : M.lt r a) (hak : M.le a k) :
    let G : LFPStrTerm Δ := .compStr .zero (.not (.eqNum .zero .zero)) .nil
    let H := bitRecStepTerm φ hφ
    let tBound : L2NumTerm (.num :: Δ) := .add (.var .here) .one
    M.bit (M.limRecVal G H tBound k ρ) r ↔ M.bit (M.limRecVal G H tBound a ρ) r := by
  intro G H tBound
  have hFstep := (M.bitRec_step_and_len φ hφ ρ).2
  let FkT : LFPStrTerm (.num :: .num :: .num :: Δ) :=
    .limRec G H tBound (.var .here) (renTermEnv fun v => .there (.there (.there v)))
  let FaT : LFPStrTerm (.num :: .num :: .num :: Δ) :=
    .limRec G H tBound (.var (.there .here)) (renTermEnv fun v => .there (.there (.there v)))
  let stabF : OpenFormula (.num :: .num :: .num :: Δ) :=
    .imp (.leNum (.var (.there .here)) (.var .here))
      (.and (.imp (.bit FkT (.var (.there (.there .here))))
          (.bit FaT (.var (.there (.there .here)))))
        (.imp (.bit FaT (.var (.there (.there .here))))
          (.bit FkT (.var (.there (.there .here))))))
  have hst : ∀ m : M.Num,
      stabF.Realize M.toLFPInterp (ScopedEnv.cons m (ScopedEnv.cons a (ScopedEnv.cons r ρ))) ↔
        (M.le a m →
          (M.bit (M.limRecVal G H tBound m ρ) r ↔ M.bit (M.limRecVal G H tBound a ρ) r)) :=
    fun m => by
      simp only [stabF, FkT, FaT, OpenFormula.Realize, LFPStrTerm.eval, LFPNumTerm.eval,
        M.eval_renTermEnv, env_cons_num_here, env_cons_num_there]
      exact imp_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
  refine (hst k).mp (M.open_ind stabF (ScopedEnv.cons a (ScopedEnv.cons r ρ))
    ((hst M.zero).mpr fun ha0 => by rw [M.toV0Model.eq_zero_of_le_zero ha0])
    (fun m ih => (hst (M.add m M.one)).mpr fun ham1 => by
      by_cases heq : a = M.add m M.one
      · rw [heq]
      · have ham : M.le a m := M.toV0Model.le_of_lt_succ ⟨ham1, heq⟩
        have hrm : M.lt r m := M.toV0Model.lt_of_lt_of_le hra ham
        rw [hFstep m r]
        exact ⟨fun h => ((hst m).mp ih ham).mp (h.elim (·.2) fun ⟨e, _⟩ => absurd e hrm.2),
          fun h => Or.inl ⟨hrm, ((hst m).mp ih ham).mpr h⟩⟩) k) hak

/-- `Σ₀ᴮ-BIT-REC` holds in every `VPVModel` directly via `limRecVal`
([CookNguyen2010], §8C.2 Definition 8.51). -/
theorem sigma0B_bitRec {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) (y : M.Num) :
    ∃ Z : M.Str, M.le (M.len Z) y ∧
      ∀ j : M.Num, M.lt j y →
        (M.bit Z j ↔
          φ.Realize M.toL2Interp (ScopedEnv.cons j (ScopedEnv.cons (M.cutStr Z j) ρ))) := by
  let G : LFPStrTerm Δ := .compStr .zero (.not (.eqNum .zero .zero)) .nil
  let H := bitRecStepTerm φ hφ
  let tBound : L2NumTerm (.num :: Δ) := .add (.var .here) .one
  let F : M.Num → M.Str := fun k => M.limRecVal G H tBound k ρ
  have ⟨hFlen, hFstep⟩ := M.bitRec_step_and_len φ hφ ρ
  refine ⟨F y, hFlen y, fun j hjy => ?_⟩
  have hcut : M.cutStr (F y) j = F j := M.str_ext fun r => by
    rw [M.cutStr_bit]
    by_cases hrj : M.lt r j
    · have hst := M.bitRec_stab φ hφ ρ hrj hjy.1
      dsimp only at hst
      rw [hst]
      exact ⟨(·.2), fun h => ⟨hrj, h⟩⟩
    · exact ⟨fun h => absurd h.1 hrj,
        fun h => absurd (M.toV0Model.lt_of_lt_of_le (M.l1 _ r h) (hFlen j)) hrj⟩
  have hstj := M.bitRec_stab φ hφ ρ (M.toV0Model.lt_succ_self j) (M.toV0Model.succ_le_of_lt hjy)
  dsimp only at hstj
  rw [hcut, hstj, hFstep j j]
  exact ⟨fun h => h.elim (fun ⟨hjj, _⟩ => absurd hjj (M.toV0Model.lt_irrefl j)) (·.2),
    fun h => Or.inr ⟨rfl, h⟩⟩

private def addPow2QFormula : OpenFormula [.num, .str, .num, .num] :=
  .and (.leNum (.var (.there (.there .here))) (.var .here))
    (.not (.bit (.svar (.there .here)) (.var .here)))

private def addPow2BitFormula : OpenFormula [.num, .num, .str, .num] :=
  .or (.eqNum (.var .here) (.var (.there .here)))
    (.and (.and (.leNum (.var (.there .here)) (.var .here))
        (.not (.eqNum (.var (.there .here)) (.var .here))))
      (.bit (.svar (.there (.there .here))) (.var .here)))

private def addPow2Term {Γ : List Sort2} (L : LFPStrTerm Γ) (r n : LFPNumTerm Γ) : LFPStrTerm Γ :=
  let qTerm : LFPNumTerm Γ :=
    .minNum (.add (.var (.there (.there .here))) .one) addPow2QFormula
      (.consStr L (.consNum r (.consNum n .nil)))
  .compStr (.add (.var (.there (.there .here))) .one) addPow2BitFormula
    (.consNum qTerm (.consStr L (.consNum n .nil)))

private def addPow2 (L : M.Str) (r n : M.Num) : M.Str :=
  let q := M.minNumVal (.add (.var (.there (.there .here))) .one) addPow2QFormula
    (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty)))
  M.compStrVal (.add (.var (.there (.there .here))) .one) addPow2BitFormula
    (ScopedEnv.cons q (ScopedEnv.cons L (ScopedEnv.cons n ScopedEnv.empty)))

private theorem eval_addPow2Term {Γ : List Sort2} (L : LFPStrTerm Γ) (r n : LFPNumTerm Γ)
    (ρ : Env M.Num M.Str Γ) :
    (addPow2Term L r n).eval M.toLFPInterp ρ =
      M.addPow2 (L.eval M.toLFPInterp ρ) (r.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) := rfl

private theorem addPow2_spec {L : M.Str} {r n : M.Num}
    (hL : M.le (M.len L) n) (hrn : M.le r n) : IsAddPow2 M.toL2Interp L (M.addPow2 L r n) r n := by
  let ρq : Env M.Num M.Str [.str, .num, .num] :=
    ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty))
  let q := M.minNumVal (.add (.var (.there (.there .here))) .one) addPow2QFormula ρq
  have hqn1 : M.lt q (M.add n M.one) := M.toV0Model.not_le_iff_lt.mp fun hge =>
    M.minNum_minimal _ addPow2QFormula ρq n (M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self n)
      hge) ⟨hrn, fun h => M.toV0Model.not_lt_of_le hL (M.l1 L n h)⟩
  have hqsat := M.minNum_sat _ addPow2QFormula ρq hqn1
  have hqn : M.le q n := M.toV0Model.le_of_lt_succ hqn1
  refine ⟨q, hqsat.1, hqn, hqsat.2, fun t hrt htq => Classical.byContradiction fun hnLt =>
    M.minNum_minimal _ addPow2QFormula ρq t htq ⟨hrt, hnLt⟩,
    M.compStr_len_le _ _ _, fun j => ?_⟩
  change M.bit (M.addPow2 L r n) j ↔ _
  rw [addPow2, M.compStr_bit]
  change M.lt j (M.add n M.one) ∧ (j = q ∨ (M.le q j ∧ q ≠ j) ∧ M.bit L j) ↔ _
  exact ⟨(·.2), fun h => ⟨h.elim (fun e => (M.b11 j n).mp (e ▸ hqn))
    fun ⟨_, hLj⟩ => (M.b11 j n).mp (M.le_trans (M.l1 L j hLj).1 hL), h⟩⟩

private def strLeOpen {Γ : List Sort2} (A B : LFPStrTerm Γ) : OpenFormula Γ :=
  evalSigma0BOpen ViModel.strLe2 ViModel.strLe2_isSigma0B (.consStr A (.consStr B .nil))

private theorem realize_strLeOpen {Γ : List Sort2} (A B : LFPStrTerm Γ) (ρ : Env M.Num M.Str Γ) :
    (strLeOpen A B).Realize M.toLFPInterp ρ ↔
      M.toL2Interp.strLe (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ) := by
  rw [strLeOpen, M.realize_evalSigma0BOpen]
  exact M.toV0Model.realize_strLe2 (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)

private def sindMkTerm {Δ : List Sort2} : LFPStrTerm (.num :: .str :: .str :: Δ) :=
  let pTerm : LFPNumTerm (.num :: .num :: .str :: .str :: Δ) :=
    subTermOf (.len (.svar (.there (.there (.there .here))))) (.add (.var (.there .here)) .one)
  .compStr (.len (.there (.there .here)))
    (.or (.bit (.svar (.there (.there .here))) (.var .here)) (.eqNum (.var .here) pTerm))
    (renTermEnv id)

private def sindStepTerm {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B) :
    LFPStrTerm (.num :: .str :: .str :: Δ) :=
  let condOpen : OpenFormula (.num :: .str :: .str :: .str :: Δ) :=
    .and (strLeOpen (.svar (.there .here)) (.svar (.there (.there (.there .here)))))
      (evalSigma0BOpen φ hφ (.consStr (.svar (.there .here))
        (renTermEnv fun v => .there (.there (.there (.there v))))))
  .compStr (.len (.there (.there .here)))
    (.or (.and condOpen (.bit (.svar (.there .here)) (.var .here)))
      (.and (.not condOpen) (.bit (.svar (.there (.there .here))) (.var .here))))
    (.consStr sindMkTerm (.consStr (.svar (.there .here))
      (.consStr (.svar (.there (.there .here))) (renTermEnv fun v => .there (.there (.there v))))))

private theorem sub_succ_add_one {k n : M.Num} (hk1 : M.le (M.add k M.one) n) :
    M.add (M.sub n (M.add k M.one)) M.one = M.sub n k := by
  have h1 : M.add (M.add (M.sub n (M.add k M.one)) M.one) k = n :=
    (M.toV0Model.succ_add _ k).trans ((M.b4 _ k).symm.trans (M.sub_add_cancel hk1))
  exact M.toV0Model.add_right_cancel
    (h1.trans (M.sub_add_cancel (M.le_trans (M.b8 k M.one) hk1)).symm)

private theorem eval_sindStepTerm {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) {Y L : M.Str} {k : M.Num}
    (hL : M.le (M.len L) (M.len Y)) (hk1 : M.le (M.add k M.one) (M.len Y)) :
    let p := M.sub (M.len Y) (M.add k M.one)
    ∃ Mk : M.Str, M.le (M.len Mk) (M.len Y) ∧ (∀ j, M.bit Mk j ↔ M.bit L j ∨ j = p) ∧
      ((M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)) →
        (sindStepTerm φ hφ).eval M.toLFPInterp
          (ScopedEnv.cons k (ScopedEnv.cons L (ScopedEnv.cons Y ρ))) = Mk) ∧
      (¬ (M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)) →
        (sindStepTerm φ hφ).eval M.toLFPInterp
          (ScopedEnv.cons k (ScopedEnv.cons L (ScopedEnv.cons Y ρ))) = L) := by
  intro p
  have hpn : M.lt p (M.len Y) := M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self p)
    (show M.le (M.add p M.one) (M.len Y) from (M.sub_succ_add_one hk1).symm ▸ M.sub_le (M.len Y) k)
  let σ : Env M.Num M.Str (.num :: .str :: .str :: Δ) :=
    ScopedEnv.cons k (ScopedEnv.cons L (ScopedEnv.cons Y ρ))
  let Mk := sindMkTerm.eval M.toLFPInterp σ
  have hMk_len : M.le (M.len Mk) (M.len Y) := M.compStr_len_le (.len (.there (.there .here))) _ _
  have hMk_bit : ∀ j, M.bit Mk j ↔ M.bit L j ∨ j = p := fun j => by
    simp only [Mk, sindMkTerm, LFPStrTerm.eval, M.eval_renTermEnv_id, M.compStr_bit,
      OpenFormula.Realize, L2NumTerm.eval, LFPNumTerm.eval, eval_subTermOf, σ, env_cons_num_here,
      env_cons_num_there, env_cons_str_here, env_cons_str_there]
    exact ⟨(·.2), fun h =>
      ⟨h.elim (fun hL' => M.toV0Model.lt_of_lt_of_le (M.l1 L j hL') hL) (· ▸ hpn), h⟩⟩
  have hρ1 : (renTermEnv fun v => .there (.there (.there v))).eval M.toLFPInterp σ = ρ :=
    M.eval_renTermEnv_eq _ ρ fun _ => rfl
  have hρ2 (j : M.Num) : (renTermEnv fun v => .there (.there (.there (.there v)))).eval
      M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons Mk (ScopedEnv.cons L (ScopedEnv.cons Y ρ))) :
        Env M.Num M.Str (.num :: .str :: .str :: .str :: Δ)) = ρ :=
    M.eval_renTermEnv_eq _ ρ fun _ => rfl
  let cond := M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)
  have hHbit (j : M.Num) : M.bit ((sindStepTerm φ hφ).eval M.toLFPInterp σ) j ↔
      (cond ∧ M.bit Mk j) ∨ (¬ cond ∧ M.bit L j) := by
    unfold sindStepTerm
    simp only [LFPStrTerm.eval, TermEnv.eval, hρ1, σ, env_cons_num_there, env_cons_str_here,
      env_cons_str_there, M.compStr_bit, OpenFormula.Realize, M.realize_strLeOpen,
      M.realize_evalSigma0BOpen, L2NumTerm.eval, LFPNumTerm.eval, env_cons_num_here]
    rw [show sindMkTerm.eval M.toLFPInterp σ = Mk from rfl, hρ2 j]
    exact ⟨(·.2), fun h =>
      ⟨h.elim (fun ⟨_, hM⟩ => M.toV0Model.lt_of_lt_of_le (M.l1 Mk j hM) hMk_len)
        (fun ⟨_, hL'⟩ => M.toV0Model.lt_of_lt_of_le (M.l1 L j hL') hL), h⟩⟩
  exact ⟨Mk, hMk_len, hMk_bit,
    fun hc => M.str_ext fun j => by simpa [cond, hc] using hHbit j,
    fun hnc => M.str_ext fun j => by simpa [cond, hnc] using hHbit j⟩

private def sindFTerm {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B) :
    LFPStrTerm (.num :: .str :: Δ) :=
  .limRec (.compStr .zero (.not (.eqNum .zero .zero)) .nil) (sindStepTerm φ hφ)
    (.len (.there .here)) (.var .here) (renTermEnv fun v => .there v)

private def sindSeq {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B)
    (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num) : M.Str :=
  M.limRecVal (.compStr .zero (.not (.eqNum .zero .zero)) .nil) (sindStepTerm φ hφ)
    (.len (.there .here)) k (ScopedEnv.cons Y ρ)

private theorem sindSeq_len_le {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B)
    (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num) :
    M.le (M.len (M.sindSeq φ hφ ρ Y k)) (M.len Y) := by
  by_cases hk0 : k = M.zero
  · subst hk0
    unfold sindSeq
    rw [M.limRec_zero]
    exact M.le_trans (M.compStr_len_le .zero _ ScopedEnv.empty) (M.b9 (M.len Y))
  · obtain ⟨p, _, hp⟩ := M.b12 hk0
    exact hp ▸ M.limRec_succ_len_le _ (sindStepTerm φ hφ) (.len (.there .here)) p
      (ScopedEnv.cons Y ρ)

private def lowZeroFormula : BoundedFormula2 [.num, .str] :=
  .bAllNum (.var .here) (.not (.bit (.there (.there .here)) (.var .here)))

private def sindInvOpen {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B) :
    OpenFormula (.num :: .str :: Δ) :=
  let rTerm : LFPNumTerm (.num :: .str :: Δ) := subTermOf (.len (.svar (.there .here))) (.var .here)
  let UTerm := addPow2Term (sindFTerm φ hφ) rTerm (.len (.svar (.there .here)))
  .imp (.leNum (.var .here) (.len (.svar (.there .here))))
    (.and (evalSigma0BOpen lowZeroFormula (by trivial)
        (.consNum rTerm (.consStr (sindFTerm φ hφ) .nil)))
      (.and (strLeOpen (sindFTerm φ hφ) (.svar (.there .here)))
        (.and (evalSigma0BOpen φ hφ
            (.consStr (sindFTerm φ hφ) (renTermEnv fun v => .there (.there v))))
          (.imp (strLeOpen UTerm (.svar (.there .here)))
            (.not (evalSigma0BOpen φ hφ
              (.consStr UTerm (renTermEnv fun v => .there (.there v)))))))))

private theorem realize_sindInvOpen {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num) :
    let F := M.sindSeq φ hφ ρ Y k
    let U := M.addPow2 F (M.sub (M.len Y) k) (M.len Y)
    (sindInvOpen φ hφ).Realize M.toLFPInterp (ScopedEnv.cons k (ScopedEnv.cons Y ρ)) ↔
      (M.le k (M.len Y) →
        (∀ j : M.Num, M.lt j (M.sub (M.len Y) k) → ¬ M.bit F j) ∧
        M.toL2Interp.strLe F Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons F ρ) ∧
        (M.toL2Interp.strLe U Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U ρ))) := by
  have h1 : (renTermEnv fun v => .there v).eval M.toLFPInterp
      (ScopedEnv.cons k (ScopedEnv.cons Y ρ) : Env M.Num M.Str (.num :: .str :: Δ)) =
      (ScopedEnv.cons Y ρ : Env M.Num M.Str (.str :: Δ)) := M.eval_renTermEnv_eq _ _ fun _ => rfl
  have h2 : (renTermEnv fun v => .there (.there v)).eval M.toLFPInterp
      (ScopedEnv.cons k (ScopedEnv.cons Y ρ) : Env M.Num M.Str (.num :: .str :: Δ)) = ρ :=
    M.eval_renTermEnv_eq _ ρ fun _ => rfl
  unfold sindInvOpen
  simp only [OpenFormula.Realize, M.realize_evalSigma0BOpen, M.realize_strLeOpen, TermEnv.eval,
    sindFTerm, M.eval_addPow2Term, LFPStrTerm.eval, LFPNumTerm.eval, eval_subTermOf, h1, h2,
    lowZeroFormula, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
    env_cons_str_here, sindSeq]
  rfl

private theorem sindInvOpen_step {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num)
    (ih : (sindInvOpen φ hφ).Realize M.toLFPInterp (ScopedEnv.cons k (ScopedEnv.cons Y ρ))) :
    (sindInvOpen φ hφ).Realize M.toLFPInterp
      (ScopedEnv.cons (M.add k M.one) (ScopedEnv.cons Y ρ)) := by
  let n := M.len Y
  let F := M.sindSeq φ hφ ρ Y
  refine (M.realize_sindInvOpen φ hφ ρ Y (M.add k M.one)).mpr fun hk1n => ?_
  obtain ⟨hlow, hLY, hφL, hUY⟩ :=
    (M.realize_sindInvOpen φ hφ ρ Y k).mp ih (M.le_trans (M.b8 k M.one) hk1n)
  let p := M.sub n (M.add k M.one)
  have hp1 : M.add p M.one = M.sub n k := M.sub_succ_add_one hk1n
  have hpn : M.lt p n := M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self p)
    (show M.le (M.add p M.one) n from hp1.symm ▸ M.sub_le n k)
  obtain ⟨Mk, hMk_len, hMk_bit, hHyes, hHno⟩ :=
    M.eval_sindStepTerm φ hφ ρ (M.sindSeq_len_le φ hφ ρ Y k) hk1n
  have ⟨haddLMk, haddMkU⟩ := M.toV0Model.isAddPow2_setBit (U := M.addPow2 (F k) (M.sub n k) n)
    hpn (fun j hjp => hlow j (hp1 ▸ (M.b11 j p).mp hjp)) hMk_len hMk_bit
  have hFstep {Z : M.Str} (hZ : M.le (M.len Z) n)
      (hH : (sindStepTerm φ hφ).eval M.toLFPInterp
        (ScopedEnv.cons k (ScopedEnv.cons (F k) (ScopedEnv.cons Y ρ))) = Z) :
      M.sindSeq φ hφ ρ Y (M.add k M.one) = Z := M.str_ext fun j => by
    rw [show M.bit (M.sindSeq φ hφ ρ Y (M.add k M.one)) j ↔ M.lt j n ∧ M.bit Z j from
      hH ▸ M.limRec_succ _ (sindStepTerm φ hφ) (.len (.there .here)) k (ScopedEnv.cons Y ρ) j]
    exact ⟨(·.2), fun hZj => ⟨M.toV0Model.lt_of_lt_of_le (M.l1 Z j hZj) hZ, hZj⟩⟩
  by_cases hcond : M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)
  · rw [hFstep hMk_len (hHyes hcond)]
    have hspec : IsAddPow2 M.toL2Interp (F k) (M.addPow2 (F k) (M.sub n k) n)
        (M.add p M.one) n := by
      rw [hp1]
      exact M.addPow2_spec (M.sindSeq_len_le φ hφ ρ Y k) (M.sub_le n k)
    rw [M.toV0Model.isAddPow2_unique (M.addPow2_spec hMk_len (M.sub_le n _)) (haddMkU hspec)]
    exact ⟨fun j hjp h => ((hMk_bit j).mp h).elim
        (fun hL => hlow j (hp1 ▸ (M.b11 j p).mp hjp.1) hL) (fun e => hjp.2 e),
      hcond.1, hcond.2, hUY⟩
  · rw [hFstep (M.sindSeq_len_le φ hφ ρ Y k) (hHno hcond),
      M.toV0Model.isAddPow2_unique
        (M.addPow2_spec (M.sindSeq_len_le φ hφ ρ Y k) (M.sub_le n _)) haddLMk]
    exact ⟨fun j hjp => hlow j (hp1 ▸ (M.b11 j p).mp hjp.1), hLY, hφL,
      fun hle hφM => hcond ⟨hle, hφM⟩⟩

/-- `Σ₀ᴮ-SIND` holds in every `VPVModel` ([CookNguyen2010], §8C.1 Theorem 8.48), proved via
MSB-to-LSB binary search realized by `limRecVal`. -/
theorem sigma0B_sind {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B)
    (ρ : Env M.Num M.Str Δ) (Y : M.Str)
    (hbase : ∀ E : M.Str, M.len E = M.zero →
      φ.Realize M.toL2Interp (ScopedEnv.cons E ρ))
    (hstep : ∀ X X' : M.Str, M.toL2Interp.strLt X Y →
      M.toL2Interp.IsStrSucc X X' →
      φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) →
      φ.Realize M.toL2Interp (ScopedEnv.cons X' ρ)) :
    φ.Realize M.toL2Interp (ScopedEnv.cons Y ρ) := by
  by_contra hnY
  let n := M.len Y
  let F := M.sindSeq φ hφ ρ Y
  have hfin := (M.realize_sindInvOpen φ hφ ρ Y n).mp
    (M.open_ind (sindInvOpen φ hφ) (ScopedEnv.cons Y ρ) ?_ (M.sindInvOpen_step φ hφ ρ Y) n)
    (M.toV0Model.le_refl n)
  · obtain ⟨_, hFY, hφF, hUY⟩ := hfin
    have hsucc := M.toV0Model.isAddPow2_zero_isStrSucc
      (M.addPow2_spec (M.sindSeq_len_le φ hφ ρ Y n) (M.b9 n))
    have hFltY : M.toL2Interp.strLt (F n) Y := hFY.resolve_left fun e => hnY (e ▸ hφF)
    exact (M.sub_self n ▸ hUY) (hsucc.2 Y hFltY)
      (hstep (F n) (M.addPow2 (F n) M.zero n) hFltY hsucc hφF)
  · refine (M.realize_sindInvOpen φ hφ ρ Y M.zero).mpr fun _ => ?_
    have hE0 : M.len (F M.zero) = M.zero := M.toV0Model.eq_zero_of_le_zero (by
      change M.le (M.len (F M.zero)) M.zero
      unfold F sindSeq
      rw [M.limRec_zero]
      exact M.compStr_len_le .zero _ ScopedEnv.empty)
    have hEbit : ∀ j, ¬ M.bit (F M.zero) j :=
      fun j h => M.toV0Model.not_lt_zero j (show M.lt j M.zero from hE0 ▸ M.l1 _ j h)
    refine ⟨fun j _ => hEbit j, M.toV0Model.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ =>
      hEbit m hEm, hbase (F M.zero) hE0, fun hUY _ => ?_⟩
    rw [M.sub_zero] at hUY
    rcases M.addPow2_spec (hE0.symm ▸ M.b9 n) (M.toV0Model.le_refl n) with
      ⟨q, hnq, hqn, _, _, _, hUbit⟩
    exact M.toV0Model.not_lt_of_le (M.toV0Model.len_le_of_strLe hUY)
      (M.l1 _ n ((hUbit n).mpr (Or.inl (M.b7 q n hqn hnq).symm)))

/-- `TV^0 ≤ VPV`: every `VPVModel` is a `TV0Model` ([CookNguyen2010], §8C.1 Theorem 8.48). -/
@[expose] def toTV0Model : TV0Model.{u} where
  toViModel := M.toV0Model
  sind := M.sigma0B_sind

end VPVModel

/-! ### 4. Standard `(ℕ, ℕ)` `TV^i` Model and Non-Vacuity Witnesses -/

/-- Standard `(ℕ, ℕ)` model of `TV^i` for every `i : ℕ`. -/
@[expose] noncomputable def standardTViModel (i : ℕ) : TViModel.{0} i :=
  (standardViModel (i + 1)).toTViModel

/-- `TViModel i` is consistent (non-empty) for every `i : ℕ`. -/
noncomputable instance (i : ℕ) : Nonempty (TViModel.{0} i) := ⟨standardTViModel i⟩

-- Concrete non-vacuity and exposure witnesses: V^0 <= TV^0 <= V^1 <= TV^1 <= V^2 is inhabited and
-- carrier/projection equalities hold definitionally across module boundaries.
private example : Nonempty V0Model.{0} ∧ Nonempty TV0Model.{0} ∧ Nonempty (ViModel.{0} 1) ∧
    Nonempty (TViModel.{0} 1) :=
  let m2 : ViModel.{0} 2 := standardViModel 2
  let tv1 : TViModel.{0} 1 := m2.toTViModel
  let v1 : ViModel.{0} 1 := tv1.toVi
  let tv0 : TV0Model.{0} := v1.toTViModel
  ⟨⟨tv0.toViModel⟩, ⟨tv0⟩, ⟨v1⟩, ⟨tv1⟩⟩

private example (i : ℕ) (M : ViModel.{u} (i + 1)) (V : VPVModel.{u}) :
    (standardViModel i).Num = ℕ ∧
      (standardViModel i).toTwoBasicModel = standardTwoBasicModel ∧
      (standardTViModel i).toTwoBasicModel = standardTwoBasicModel ∧
      M.toTViModel.toL2Interp = M.toL2Interp ∧
      V.toTV0Model.toL2Interp = V.toL2Interp :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Logic.BoundedArithmetic
