/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.RSUV.FlatTranslation
public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Hierarchy
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Sharp RSUV Model Maps `M^# ⊨ V^{i+1}` and `M^# ⊨ TV^{i+1}`

This module completes the sharp model functor `M ↦ M^#` of the RSUV isomorphism
([CookNguyen2010], §8H Theorem 8.112 and Lemma 8.114):

* `toTwoSortedL2_sigmaIB_lind`, `toTwoSortedL2_sigmaIB_lmax`: derived `Σ_{i+1}ᴮ-LIND` and
  `Σ_{i+1}ᴮ-LMAX` schemes in `M^#` for any single-sorted model `M ⊨ S^{i+1}_2`.
* Bit-level arithmetic on `M^#` (`s1_log_sub`, `pow2M_succ`, `pow2M_factor_of_lt`,
  `bitM_mul_pow2_add_lt`, `bitM_mul_pow2_add_ge`, `bitM_pow2M`, `bitM_add_pow2`,
  `len_add_pow2_le`).
* `toTwoSortedVi`: `Σ_{i+1}ᴮ-COMP` in `M^#` for `M ⊨ S^{i+1}_2` via `Σ_{i+1}ᴮ-LMAX` on strictly
  increasing witness enumerations, yielding `M^# : ViModel (i + 1)`.
* `toTwoSortedTVi_sind`, `toTwoSortedTVi`: `Σ_{i+1}ᴮ-SIND` in `M^#` for `M ⊨ T^{i+1}_2` via
  `Σ^b_{i+1}-IND`, yielding `M^# : TViModel (i + 1)`.

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.RSUV.IsSortedEnum`: strictly increasing `m × y` bit-matrix
  enumeration witnessing cardinality `#X = m` for a bitset `X` below `y` in `M^#`.
* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedVi`: sharp model `M^# : ViModel (i + 1)` from
  any `M ⊨ S^{i+1}_2`.
* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedTVi`: sharp model `M^# : TViModel (i + 1)` from
  any `M ⊨ T^{i+1}_2`.

## Main results

* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedL2_sigmaIB_lind`, `toTwoSortedL2_sigmaIB_lmax`:
  `Σ_{i+1}ᴮ` length induction and maximization in `M^#` for `M ⊨ S^{i+1}_2`.
* `Cslib.Logic.BoundedArithmetic.RSUV.bitM_mul_pow2_add_lt`, `bitM_mul_pow2_add_ge`,
  `bitM_pow2M`, `bitM_add_pow2`: bit decomposition and single-bit addition laws in `M^#`.
* `Cslib.Logic.BoundedArithmetic.RSUV.isSortedEnum_lt_bound`, `isSortedEnum_insert`: strict
  cardinality bound and insertion step for sorted bitset enumerations in `M^#`.
* `Cslib.Logic.BoundedArithmetic.RSUV.toTwoSortedTVi_sind`: `Σ_{i+1}ᴮ-SIND` holds in `M^#` for
  every `M ⊨ T^{i+1}_2`.

## References

* G. Takeuti, *RSUV Isomorphisms*, in *Arithmetic, Proof Theory, and Computational Complexity*
  (1993), pp. 364-386 (`Takeuti1993`); [S. Cook and P. Nguyen, *Logical Foundations of Proof
  Complexity*][CookNguyen2010] (September 3, 2008 author draft), §8H Lemma 8.114 and Theorem 8.112.
* Direct repository dependencies and references:
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` (co-authored with
    Samuel Schlesinger, commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`) and
    `CslibFrontier/Logics/BoundedArithmetic/VPV.lean` (commit
    `aae92eda7e6abbb9c14209be41845f4b5377d89f`): `ViModel`, `BoundedFormula2`, and `Env`.
  * Samuel Schlesinger, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Hierarchy.lean` (commit
    `5c4e530803aa6bf7328093a449f7cdcc5b8ae597`) and
    `CslibFrontier/Logics/BoundedArithmetic/SingleSorted/Basic.lean`: `TViModel`, `s2Theory`,
    `t2Theory`, `s2Rel_models_lind`, and `s2Rel_models_lmax`.
-/

namespace Cslib.Logic.BoundedArithmetic.RSUV

open FirstOrder Language Cslib.Logic.FO
open Cslib.Logic.BoundedArithmetic
open Cslib.Logic.BoundedArithmetic.SingleSorted

universe u

public section

local notation:max "z₀" => zVal (R := fun _ => PEmpty)
local notation:max "Sₘ" => sVal (R := fun _ => PEmpty)
local notation:max "o₀" => sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty))
local notation:max "t₀" =>
  sVal (R := fun _ => PEmpty) (sVal (R := fun _ => PEmpty) (zVal (R := fun _ => PEmpty)))
local infixl:65 " +ₘ " => addVal (R := fun _ => PEmpty)
local infixl:70 " *ₘ " => mulVal (R := fun _ => PEmpty)
local notation:max "halfₘ" => halfVal (R := fun _ => PEmpty)
local notation:max "lenₘ" => lenVal (R := fun _ => PEmpty)
local infix:50 " ≤ₘ " => leRel (R := fun _ => PEmpty)
local infix:50 " <ₘ " => ltRel (R := fun _ => PEmpty)

section SharpInductionAndBits

variable {M : Type u} [ls2Lang.Structure M] [hM : M ⊨ s2Theory 1]

/-! ### 1. `Σ_{i+1}ᴮ-LIND` and `Σ_{i+1}ᴮ-LMAX` in `M^#` -/

private def scopedVarIdx : {Δ : List Sort2} → {s : Sort2} → ScopedVar Δ s → Fin Δ.length
  | _ :: _, _, .here => 0
  | _ :: _, _, .there v => (scopedVarIdx v).succ

private noncomputable def envToParams : {Δ : List Sort2} → Env (Log M) M Δ → Fin Δ.length → M
  | [], _ => Fin.elim0
  | .num :: _, ρ => Fin.cons (ρ .here).property.choose (envToParams ⟨fun v => ρ (.there v)⟩)
  | .str :: _, ρ => Fin.cons (ρ .here) (envToParams ⟨fun v => ρ (.there v)⟩)

omit hM in
private lemma envToParams_num {Δ : List Sort2} (ρ : Env (Log M) M Δ) (x : ScopedVar Δ .num) :
    lenₘ (envToParams ρ (scopedVarIdx x)) = (ρ x).val := by
  induction Δ with
  | nil => nomatch x
  | cons s Δ' ih =>
    cases x with
    | here => exact (ρ .here).property.choose_spec.symm
    | there x' => cases s <;> exact ih ⟨fun v => ρ (.there v)⟩ x'

omit hM in
private lemma envToParams_str {Δ : List Sort2} (ρ : Env (Log M) M Δ) (X : ScopedVar Δ .str) :
    envToParams ρ (scopedVarIdx X) = ρ X := by
  induction Δ with
  | nil => nomatch X
  | cons s Δ' ih =>
    cases X with
    | here => rfl
    | there X' => cases s <;> exact ih ⟨fun v => ρ (.there v)⟩ X'

private def flatCtxIndNum (Δ : List Sort2) : FlatCtx (.num :: Δ) (Unit ⊕ Fin (Δ.length + 1)) 0 where
  numVal
    | .here => Term.var (Sum.inl (Sum.inl ()))
    | .there x => ls2Len (Term.var (Sum.inl (Sum.inr (scopedVarIdx x).succ)))
  numWit
    | .here => Term.var (Sum.inl (Sum.inr 0))
    | .there x => Term.var (Sum.inl (Sum.inr (scopedVarIdx x).succ))
  strTerm
    | .there X => Term.var (Sum.inl (Sum.inr (scopedVarIdx X).succ))

private lemma flatCtxIndNum_ok {Δ : List Sort2} (ρ : Env (Log M) M Δ) {a : M} {k : Log M}
    (hk : k.val ≤ₘ lenₘ a) :
    (flatCtxIndNum Δ).Ok (ScopedEnv.cons k ρ)
      (Sum.elim (fun _ => k.val) (Fin.cons a (envToParams ρ))) Fin.elim0 := by
  have _ : M ⊨ basicTheory := s1_basic
  refine ⟨fun x => ?_, fun X => ?_⟩
  · cases x with
    | here => exact ⟨rfl, hk⟩
    | there x' =>
      fo_simp [flatCtxIndNum, Fin.cons_succ, envToParams_num, basic_le_refl]
      exact ⟨rfl, basic_le_refl _⟩
  · cases X with
    | there X' =>
      fo_simp [flatCtxIndNum, Fin.cons_succ, envToParams_str]
      rfl

/-- `Σ_{i+1}ᴮ` number induction up to any `y : Log M` in `M^#` for `M ⊨ S^{i+1}_2`. -/
theorem toTwoSortedL2_sigmaIB_lind {i : ℕ} [hMi : M ⊨ s2Theory (i + 1)] {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env (Log M) M Δ) (y : Log M)
    (h0 : φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons (toTwoSortedL2 M).zero ρ))
    (hstep : ∀ k : Log M, k.val <ₘ y.val →
      φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons k ρ) →
      φ.Realize (toTwoSortedL2 M)
        (ScopedEnv.cons ((toTwoSortedL2 M).add k (toTwoSortedL2 M).one) ρ)) :
    φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons y ρ) := by
  have _ : M ⊨ basicTheory := s1_basic
  let a : M := y.property.choose
  have ha : lenₘ a = y.val := y.property.choose_spec.symm
  let vK : ls2Lang.Term ((Unit ⊕ Fin (Δ.length + 1)) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl ()))
  let vA : ls2Lang.Term ((Unit ⊕ Fin (Δ.length + 1)) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr 0))
  let ψ : ls2Lang.Formula (Unit ⊕ Fin (Δ.length + 1)) :=
    ls2LeBD vK (ls2Len vA) ⟹ flatFormulaAux true (flatCtxIndNum Δ) φ
  have hψ : SingleSorted.IsSigmaB (i + 1) ψ := .imp (.rel _ _) (by
    simpa using flatFormulaAux_hasBoundedRank φ true (i + 1) (flatCtxIndNum Δ) hφ)
  have hlind := (realize_lindAxiom ψ).mp ((Theory.model_iff _).mp
    (s2Rel_models_lind (R := fun _ => PEmpty) (i := i + 1) (M := M)) _
      (Set.mem_union_right _ ⟨_, ψ, hψ, rfl⟩))
  have hψreal (m : M) : ψ.Realize (Sum.elim (fun _ => m) (Fin.cons a (envToParams ρ))) ↔
      (m ≤ₘ lenₘ a → (flatFormulaAux true (flatCtxIndNum Δ) φ).Realize
        (Sum.elim (fun _ => m) (Fin.cons a (envToParams ρ))) Fin.elim0) := by
    rw [Formula.Realize, show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _]
    fo_simp [ψ, vK, vA, Fin.cons_zero]
  have hreal (k : Log M) (hky : k.val ≤ₘ lenₘ a) :
      (flatFormulaAux true (flatCtxIndNum Δ) φ).Realize
        (Sum.elim (fun _ => k.val) (Fin.cons a (envToParams ρ))) Fin.elim0 ↔
      φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons k ρ) :=
    realize_flatFormulaAux φ true _ _ _ _ (flatCtxIndNum_ok ρ hky)
  have hres := (hψreal (lenₘ a)).mp (hlind (Fin.cons a (envToParams ρ))
    ((hψreal z₀).mpr fun _ => (hreal (toTwoSortedL2 M).zero (basic_zero_le _)).mpr h0)
    (fun m hm => (hψreal (Sₘ m)).mpr fun hsm => by
      have hma : m ≤ₘ lenₘ a := basic_le_trans (basic_le_succ_of_le (basic_le_refl m)) hsm
      obtain ⟨u, _, hu⟩ := log_downward_closed hma
      let mLog : Log M := ⟨m, u, hu.symm⟩
      have hs := hstep mLog
        ((basic_lt_iff_succ_le (R := fun _ => PEmpty) m y.val).mpr (ha ▸ hsm))
        ((hreal mLog hma).mp ((hψreal m).mp hm hma))
      have hsmLog : ((toTwoSortedL2 M).add mLog (toTwoSortedL2 M).one).val = Sₘ m :=
        basic_add_one (R := fun _ => PEmpty) m
      exact hsmLog ▸ (hreal _ (hsmLog.symm ▸ hsm)).mpr hs) a) (basic_le_refl _)
  exact (hreal y (ha ▸ basic_le_refl _)).mp (by simpa only [ha] using hres)

/-- `Σ_{i+1}ᴮ` number maximization up to `y : Log M` in `M^#` for `M ⊨ S^{i+1}_2`. -/
theorem toTwoSortedL2_sigmaIB_lmax {i : ℕ} [hMi : M ⊨ s2Theory (i + 1)] {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env (Log M) M Δ) (y : Log M)
    {w₀ : Log M} (hw₀ : w₀.val ≤ₘ y.val)
    (h0 : φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons w₀ ρ)) :
    ∃ m : Log M, m.val ≤ₘ y.val ∧ φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons m ρ) ∧
      ∀ z : Log M, z.val ≤ₘ y.val → m.val <ₘ z.val →
        ¬ φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons z ρ) := by
  have _ : M ⊨ basicTheory := s1_basic
  let a : M := y.property.choose
  have ha : lenₘ a = y.val := y.property.choose_spec.symm
  let ψ : ls2Lang.Formula (Unit ⊕ Fin (Δ.length + 1)) := flatFormulaAux true (flatCtxIndNum Δ) φ
  have hψ : SingleSorted.IsSigmaB (i + 1) ψ := by
    simpa using flatFormulaAux_hasBoundedRank φ true (i + 1) (flatCtxIndNum Δ) hφ
  have hlmax := (realize_lmaxAxiom ψ).mp ((Theory.model_iff _).mp
    (s2Rel_models_lmax (R := fun _ => PEmpty) (i := i + 1) (M := M)) _
      (Set.mem_union_right _ ⟨_, ψ, hψ, rfl⟩))
  have hreal (k : Log M) (hka : k.val ≤ₘ lenₘ a) :
      ψ.Realize (Sum.elim (fun _ => k.val) (Fin.cons a (envToParams ρ))) ↔
        φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons k ρ) := by
    rw [Formula.Realize, show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _]
    exact realize_flatFormulaAux φ true _ _ _ _ (flatCtxIndNum_ok ρ hka)
  obtain ⟨m, hma, hψm, hmax⟩ := hlmax a (Fin.cons a (envToParams ρ))
    ⟨w₀.val, ha.symm ▸ hw₀, (hreal w₀ (ha.symm ▸ hw₀)).mpr h0⟩
  obtain ⟨um, _, hum⟩ := log_downward_closed hma
  let mLog : Log M := ⟨m, um, hum.symm⟩
  exact ⟨mLog, ha ▸ hma, (hreal mLog hma).mp hψm,
    fun z hzy hmz hφz => hmax z.val (ha.symm ▸ hzy) hmz ((hreal z (ha.symm ▸ hzy)).mpr hφz)⟩

/-! ### 2. `Log(M)` Subtraction and Bit-Decomposition Arithmetic -/

/-- Exact subtraction in `Log(M)`: `a ≤ b → ∃ d ∈ Log(M), a + d = b`. -/
theorem s1_log_sub {a b : Log M} (h : a.val ≤ₘ b.val) :
    ∃ d : Log M, a.val +ₘ d.val = b.val := by
  have _ : M ⊨ basicTheory := s1_basic
  let φ : BoundedFormula2 [.num, .num] :=
    .imp (.leNum (.var (.there .here)) (.var .here))
      (.bExNum (.add (.var .here) .one)
        (.eqNum (.add (.var (.there (.there .here))) (.var .here)) (.var (.there .here))))
  have hreal (k : Log M) : φ.Realize (toTwoSortedL2 M)
      (ScopedEnv.cons k (ScopedEnv.cons a ScopedEnv.empty)) ↔
      (a.val ≤ₘ k.val → ∃ d : Log M, d.val <ₘ k.val +ₘ o₀ ∧ a.val +ₘ d.val = k.val) := by
    simp only [φ, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
      toTwoSortedL2_lt_iff, Subtype.ext_iff]
  obtain ⟨d, _, hd⟩ := (hreal b).mp (toTwoSortedL2_sigmaIB_lind (i := 0) φ (by trivial)
    (ScopedEnv.cons a ScopedEnv.empty) b
    ((hreal _).mpr fun ha0 => ⟨(toTwoSortedL2 M).zero,
        by simpa only [basic_add_one] using basic_lt_succ_self (z₀ : M),
        (basic_add_zero a.val).trans (basic_le_antisymm ha0 (basic_zero_le a.val))⟩)
    (fun k _ ih => (hreal _).mpr fun hak1 => by
      have hk1 : ((toTwoSortedL2 M).add k (toTwoSortedL2 M).one).val = Sₘ k.val :=
        basic_add_one (R := fun _ => PEmpty) k.val
      by_cases heq : a.val = Sₘ k.val
      · exact ⟨(toTwoSortedL2 M).zero,
          ⟨basic_zero_le _, by
            change z₀ ≠ (k.val +ₘ o₀) +ₘ o₀
            rw [basic_add_one]
            exact (basic_succ_ne_zero _).symm⟩,
          (basic_add_zero a.val).trans (heq.trans (basic_add_one k.val).symm)⟩
      · obtain ⟨d, hdlt, hd⟩ := (hreal k).mp ih (basic_le_of_lt_succ ⟨hk1 ▸ hak1, heq⟩)
        refine ⟨(toTwoSortedL2 M).add d (toTwoSortedL2 M).one, ?_,
          (basic_add_assoc a.val d.val o₀).trans (congrArg (· +ₘ o₀) hd)⟩
        change d.val +ₘ o₀ <ₘ (k.val +ₘ o₀) +ₘ o₀
        rw [basic_add_one] at hdlt
        rw [basic_add_one, basic_add_one, basic_add_one]
        exact (basic_lt_iff_succ_le (R := fun _ => PEmpty) _ _).mpr (by
          rw [← basic_add_one (R := fun _ => PEmpty) (Sₘ d.val),
            ← basic_add_one (R := fun _ => PEmpty) (Sₘ k.val)]
          exact basic_add_le_add ((basic_lt_iff_succ_le _ _).mp hdlt) (basic_le_refl o₀))) ) h
  exact ⟨d, hd⟩

/-- `2^(x + 1) = 2 · 2^x` in every model of `S^1_2`. -/
theorem pow2M_succ (x : Log M) :
    pow2M ((toTwoSortedL2 M).add x (toTwoSortedL2 M).one) = t₀ *ₘ pow2M x := by
  have _ : M ⊨ basicTheory := s1_basic
  rw [pow2M_add x (toTwoSortedL2 M).one,
    pow2M_eq_one_smash (toTwoSortedL2 M).one (basic_len_one (R := fun _ => PEmpty)),
    basic_smash_comm, basic_one_smash_eq_two_mul_half (R := fun _ => PEmpty)
      (basic_succ_ne_zero z₀)]
  have hh1 : halfₘ (o₀ : M) = z₀ :=
    (basic_half_eq_iff (R := fun _ => PEmpty) o₀ z₀).mpr (Or.inr (by rw [basic_mul_zero]))
  rw [hh1, basic_smash_comm, basic_zero_smash, basic_mul_one, basic_mul_comm]

/-- `a < b → ∃ d ∈ Log(M), 2^b = (2 · 2^d) · 2^a` in every model of `S^1_2`. -/
theorem pow2M_factor_of_lt {a b : Log M} (hab : a.val <ₘ b.val) :
    ∃ d : Log M, pow2M b = t₀ *ₘ pow2M d *ₘ pow2M a := by
  have _ : M ⊨ basicTheory := s1_basic
  let a1 : Log M := (toTwoSortedL2 M).add a (toTwoSortedL2 M).one
  have ha1b : a1.val ≤ₘ b.val := by
    change a.val +ₘ o₀ ≤ₘ b.val
    rw [basic_add_one]
    exact (basic_lt_iff_succ_le (R := fun _ => PEmpty) a.val b.val).mp hab
  obtain ⟨d, hd⟩ := s1_log_sub ha1b
  refine ⟨d, ?_⟩
  have hbe : b = ⟨a1.val +ₘ d.val, log_add_mem a1 d⟩ := Subtype.ext hd.symm
  rw [hbe, pow2M_add a1 d, pow2M_succ a, ← basic_mul_assoc, basic_mul_comm (pow2M a) (pow2M d),
    basic_mul_assoc]

/-- Low bits of `Q · 2^k + r` (positions `j < k`) depend only on `r`. -/
theorem bitM_mul_pow2_add_lt {Q r : M} {k j : Log M} (hjk : j.val <ₘ k.val) :
    bitM (Q *ₘ pow2M k +ₘ r) j ↔ bitM r j := by
  have _ : M ⊨ basicTheory := s1_basic
  obtain ⟨d, hpowk⟩ := pow2M_factor_of_lt hjk
  obtain ⟨qr, _, rr, hrr, hr'⟩ := s1_divMod_pow2 r j
  have hdec : Q *ₘ pow2M k +ₘ r = (qr +ₘ t₀ *ₘ (Q *ₘ pow2M d)) *ₘ pow2M j +ₘ rr := by
    rw [hr', hpowk, basic_add_assoc, basic_mul_comm (qr +ₘ _), basic_mul_add,
      basic_mul_comm (pow2M j) qr, basic_mul_comm (pow2M j), basic_add_comm (qr *ₘ pow2M j),
      basic_mul_assoc Q (t₀ *ₘ pow2M d), basic_mul_assoc Q t₀, basic_mul_comm Q t₀,
      ← basic_mul_assoc t₀ Q]
  exact ⟨fun h => (bitM_iff _ _).mpr ⟨qr, rr, hrr, hr',
      (basic_half_add_two_mul qr _).2.mp ((bitM_iff_forall _ j).mp h _ rr hrr hdec)⟩,
    fun h => (bitM_iff _ _).mpr ⟨_, rr, hrr, hdec,
      (basic_half_add_two_mul qr _).2.mpr ((bitM_iff_forall r j).mp h qr rr hrr hr')⟩⟩

/-- High bits of `Q · 2^k + r` (`r < 2^k`, position `k + d`) equal bit `d` of `Q`. -/
theorem bitM_mul_pow2_add_ge {Q r : M} {k : Log M} (hr : r <ₘ pow2M k) (d : Log M) :
    bitM (Q *ₘ pow2M k +ₘ r) ((toTwoSortedL2 M).add k d) ↔ bitM Q d := by
  have _ : M ⊨ basicTheory := s1_basic
  obtain ⟨Q', _, s, hs, hQ⟩ := s1_divMod_pow2 Q d
  have hpow : pow2M ((toTwoSortedL2 M).add k d) = pow2M d *ₘ pow2M k := by
    rw [pow2M_add k d, basic_mul_comm]
  have hr' : s *ₘ pow2M k +ₘ r <ₘ pow2M ((toTwoSortedL2 M).add k d) := by
    rw [hpow]
    have h1 : s *ₘ pow2M k +ₘ r <ₘ Sₘ s *ₘ pow2M k := by
      rw [basic_mul_comm (Sₘ s), basic_mul_succ, basic_mul_comm (pow2M k) s]
      exact basic_add_lt_add_left hr
    exact basic_lt_of_lt_of_le h1 (basic_mul_le_mul (R := fun _ => PEmpty)
      ((basic_lt_iff_succ_le (R := fun _ => PEmpty) s (pow2M d)).mp hs) (basic_le_refl _))
  have hdec : Q *ₘ pow2M k +ₘ r =
      Q' *ₘ pow2M ((toTwoSortedL2 M).add k d) +ₘ (s *ₘ pow2M k +ₘ r) := by
    rw [hQ, hpow, basic_add_assoc, basic_mul_comm (Q' *ₘ _ +ₘ s), basic_mul_add,
      basic_mul_comm (pow2M k), basic_mul_comm (pow2M k) s, basic_mul_assoc Q']
  exact ⟨fun h => (bitM_iff _ _).mpr ⟨Q', s, hs, hQ, (bitM_iff_forall _ _).mp h Q' _ hr' hdec⟩,
    fun h => (bitM_iff _ _).mpr ⟨Q', _, hr', hdec, (bitM_iff_forall Q d).mp h Q' s hs hQ⟩⟩

/-- Bit characterization of `pow2M k`: `Bit(j, 2^k) ↔ j = k`. -/
@[simp, scoped grind =]
theorem bitM_pow2M (k j : Log M) : bitM (pow2M k) j ↔ j = k := by
  have _ : M ⊨ basicTheory := s1_basic
  rcases basic_le_total (R := fun _ => PEmpty) k.val j.val with hjk | hkj
  · by_cases heq : j.val = k.val
    · have h : j = k := Subtype.ext heq
      subst h
      exact iff_of_true (bitM_of_succ_eq_len (pow2M j) j (len_pow2M j).symm) rfl
    · have hlt : j.val <ₘ k.val := ⟨hjk, heq⟩
      have h0 : (pow2M k : M) = o₀ *ₘ pow2M k +ₘ z₀ := by rw [basic_one_mul, basic_add_zero]
      rw [h0, bitM_mul_pow2_add_lt hlt]
      exact iff_of_false (bitM_zero j) fun e => heq (congrArg Subtype.val e)
  · by_cases heq : k.val = j.val
    · have h : j = k := Subtype.ext heq.symm
      subst h
      exact iff_of_true (bitM_of_succ_eq_len (pow2M j) j (len_pow2M j).symm) rfl
    · exact iff_of_false (fun hb =>
        (basic_not_le_iff_lt _ _).mpr (len_pow2M k ▸ bitM_lt_len (pow2M k) j hb)
          ((basic_lt_iff_succ_le _ _).mp ⟨hkj, heq⟩)) fun e => heq (congrArg Subtype.val e.symm)

private lemma bitM_add_pow2_gt {X : M} {p j : Log M} (hnp : ¬ bitM X p) (hpj : p.val <ₘ j.val) :
    bitM (X +ₘ pow2M p) j ↔ bitM X j := by
  have _ : M ⊨ basicTheory := s1_basic
  obtain ⟨qp, _, rp, hrp, hXp⟩ := s1_divMod_pow2 X p
  have hpeven : t₀ *ₘ halfₘ qp = qp :=
    ((basic_half_eq_iff (R := fun _ => PEmpty) qp (halfₘ qp)).mp rfl).resolve_right fun hodd =>
      hnp ((bitM_iff _ _).mpr ⟨qp, rp, hrp, hXp, hodd.symm⟩)
  obtain ⟨d, hpowj⟩ := pow2M_factor_of_lt hpj
  obtain ⟨Qj, _, Rj, hRj, hXj⟩ := s1_divMod_pow2 X j
  obtain ⟨qR, _, rR, hrR, hRj'⟩ := s1_divMod_pow2 Rj p
  have hcomb : X = (Qj *ₘ (t₀ *ₘ pow2M d) +ₘ qR) *ₘ pow2M p +ₘ rR := by
    rw [hXj, hRj', hpowj, basic_add_assoc, basic_mul_comm (Qj *ₘ _ +ₘ qR), basic_mul_add,
      basic_mul_comm (pow2M p) qR, basic_mul_comm (pow2M p), basic_mul_assoc Qj]
  have hqeq := (basic_divMod_unique hrp hrR (hXp.symm.trans hcomb)).1
  have hqReven : t₀ *ₘ halfₘ qR = qR := by
    have h1 := (basic_half_add_two_mul qR (Qj *ₘ pow2M d)).2
    have hswap : t₀ *ₘ (Qj *ₘ pow2M d) = Qj *ₘ (t₀ *ₘ pow2M d) := by
      rw [basic_mul_assoc, basic_mul_comm t₀ Qj, ← basic_mul_assoc]
    rw [basic_add_comm qR, hswap, ← hqeq] at h1
    exact ((basic_half_eq_iff (R := fun _ => PEmpty) qR (halfₘ qR)).mp rfl).resolve_right
      fun hodd => (basic_lt_succ_self (t₀ *ₘ halfₘ qp)).2 (hpeven.trans (h1.mpr hodd.symm))
  have hqRlt : halfₘ qR <ₘ pow2M d :=
    (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mp fun hge =>
      (basic_not_le_iff_lt (R := fun _ => PEmpty) _ _).mpr hRj (by
        rw [hpowj, hRj', ← hqReven]
        exact basic_le_trans (basic_mul_le_mul (R := fun _ => PEmpty)
          (basic_mul_le_mul (R := fun _ => PEmpty) (basic_le_refl t₀) hge) (basic_le_refl _))
          (basic_le_add_right _ rR))
  have h2le : Sₘ (Sₘ qR) ≤ₘ t₀ *ₘ pow2M d := by
    have hm := basic_mul_le_mul (R := fun _ => PEmpty) (basic_le_refl t₀)
      ((basic_lt_iff_succ_le (R := fun _ => PEmpty) _ _).mp hqRlt)
    rwa [basic_mul_succ, basic_two_mul, basic_add_succ, basic_add_succ, basic_add_zero,
      ← basic_two_mul, hqReven] at hm
  have hR_lt : Rj +ₘ pow2M p <ₘ pow2M j := by
    rw [hRj', ← basic_add_assoc, basic_add_comm rR, basic_add_assoc, hpowj]
    have hstep : qR *ₘ pow2M p +ₘ pow2M p +ₘ rR <ₘ Sₘ (Sₘ qR) *ₘ pow2M p := by
      rw [basic_mul_comm (Sₘ (Sₘ qR)), basic_mul_succ, basic_mul_succ, basic_mul_comm (pow2M p) qR]
      exact basic_add_lt_add_left hrR
    exact basic_lt_of_lt_of_le hstep
      (basic_mul_le_mul (R := fun _ => PEmpty) h2le (basic_le_refl _))
  have hX'j : X +ₘ pow2M p = Qj *ₘ pow2M j +ₘ (Rj +ₘ pow2M p) := by rw [hXj, ← basic_add_assoc]
  exact ⟨fun h => (bitM_iff _ _).mpr ⟨Qj, Rj, hRj, hXj, (bitM_iff_forall _ j).mp h Qj _ hR_lt hX'j⟩,
    fun h => (bitM_iff _ _).mpr
      ⟨Qj, Rj +ₘ pow2M p, hR_lt, hX'j, (bitM_iff_forall X j).mp h Qj Rj hRj hXj⟩⟩

/-- Setting an unset bit `p` of `X` by adding `2^p` toggles exactly bit `p`. -/
theorem bitM_add_pow2 {X : M} {p : Log M} (hnp : ¬ bitM X p) (j : Log M) :
    bitM (X +ₘ pow2M p) j ↔ bitM X j ∨ j = p := by
  have _ : M ⊨ basicTheory := s1_basic
  by_cases hjp : j = p
  · subst hjp
    obtain ⟨qp, _, rp, hrp, hXp⟩ := s1_divMod_pow2 X j
    have hpeven : t₀ *ₘ halfₘ qp = qp :=
      ((basic_half_eq_iff (R := fun _ => PEmpty) qp (halfₘ qp)).mp rfl).resolve_right fun hodd =>
        hnp ((bitM_iff _ _).mpr ⟨qp, rp, hrp, hXp, hodd.symm⟩)
    have hX' : X +ₘ pow2M j = Sₘ qp *ₘ pow2M j +ₘ rp := by
      rw [hXp, ← basic_add_assoc, basic_add_comm rp, basic_add_assoc,
        basic_mul_comm (Sₘ qp), basic_mul_succ, basic_mul_comm (pow2M j) qp]
    have hh : halfₘ (Sₘ qp) = halfₘ qp :=
      (basic_half_eq_iff (R := fun _ => PEmpty) (Sₘ qp) (halfₘ qp)).mpr
        (Or.inr (congrArg Sₘ hpeven))
    exact iff_of_true ((bitM_iff _ _).mpr ⟨Sₘ qp, rp, hrp, hX', by rw [hh, hpeven]⟩) (Or.inr rfl)
  · simp only [hjp, or_false]
    rcases basic_le_total (R := fun _ => PEmpty) j.val p.val with hpj | hjp'
    · exact bitM_add_pow2_gt hnp ⟨hpj, fun e => hjp (Subtype.ext e.symm)⟩
    · rw [basic_add_comm, ← basic_one_mul (R := fun _ => PEmpty) (pow2M p)]
      exact bitM_mul_pow2_add_lt ⟨hjp', fun e => hjp (Subtype.ext e)⟩

/-- Setting an unset bit `p < y` preserves `|X| ≤ y`. -/
theorem len_add_pow2_le {X : M} {p y : Log M} (hX : lenₘ X ≤ₘ y.val) (hp : p.val <ₘ y.val)
    (hnp : ¬ bitM X p) : lenₘ (X +ₘ pow2M p) ≤ₘ y.val :=
  len_le_of_bitM_bound fun j hj => by
    have _ : M ⊨ basicTheory := s1_basic
    rcases (bitM_add_pow2 hnp j).mp hj with hXj | rfl
    · exact basic_lt_of_lt_of_le (bitM_lt_len X j hXj) hX
    · exact hp

/-! ### 3. Sorted Bitset Enumerations and `Σ_{i+1}ᴮ-COMP` (`M^# ⊨ V^{i+1}`) -/

/-- Trichotomy on `Log(M)`: every `a` is either `< p`, `= p`, or `a₀ + 1` with `p ≤ a₀`. -/
theorem log_split_at (a p : Log M) :
    a.val <ₘ p.val ∨ a = p ∨
      ∃ a₀ : Log M, p.val ≤ₘ a₀.val ∧ a = (toTwoSortedL2 M).add a₀ (toTwoSortedL2 M).one := by
  have _ : M ⊨ basicTheory := s1_basic
  rcases basic_le_total (R := fun _ => PEmpty) p.val a.val with hap | hpa
  · by_cases heq : a = p
    · exact Or.inr (Or.inl heq)
    · exact Or.inl ⟨hap, fun e => heq (Subtype.ext e)⟩
  · by_cases heq : a = p
    · exact Or.inr (Or.inl heq)
    · obtain ⟨a₀, _, ha₀⟩ := (toTwoSortedTwoBasic M).b12 (x := a) fun e =>
        (basic_not_le_iff_lt _ _).mpr ⟨hpa, fun e' => heq (Subtype.ext e'.symm)⟩
          (congrArg Subtype.val e ▸ basic_zero_le p.val)
      have hsa₀ : Sₘ a₀.val = a.val :=
        (basic_add_one a₀.val).symm.trans (congrArg Subtype.val ha₀)
      exact Or.inr (Or.inr ⟨a₀,
        basic_le_of_lt_succ (hsa₀.symm ▸ ⟨hpa, fun e => heq (Subtype.ext e.symm)⟩), ha₀.symm⟩)

omit hM in
private lemma mul_add_lt_mul_of_lt {a b z y : M} [M ⊨ basicTheory]
    (hab : a <ₘ b) (hzy : z <ₘ y) : a *ₘ y +ₘ z <ₘ b *ₘ y := by
  have h1 : a *ₘ y +ₘ z <ₘ Sₘ a *ₘ y := by
    rw [basic_mul_comm (Sₘ a), basic_mul_succ, basic_mul_comm y a]
    exact basic_add_lt_add_left hzy
  exact basic_lt_of_lt_of_le h1 (basic_mul_le_mul (R := fun _ => PEmpty)
    ((basic_lt_iff_succ_le a b).mp hab) (basic_le_refl y))

/-- Bit-matrix row insertion: given `F = q · 2^(p·y) + r` (`r < 2^(p·y)`, `w₀ < y`),
`F' = (q · 2^y + 2^{w₀}) · 2^(p·y) + r` inserts row `{w₀}` at index `p` and shifts rows `≥ p`
up by one. -/
theorem bitM_insertRow {F q r : M} {y p w₀ : Log M} (hw₀y : w₀.val <ₘ y.val)
    (hr : r <ₘ pow2M ((toTwoSortedL2 M).mul p y))
    (hF : F = q *ₘ pow2M ((toTwoSortedL2 M).mul p y) +ₘ r) :
    let c := (toTwoSortedL2 M).mul p y
    let F' := (q *ₘ pow2M y +ₘ pow2M w₀) *ₘ pow2M c +ₘ r
    (∀ a z : Log M, a.val <ₘ p.val → z.val <ₘ y.val →
      (bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul a y) z) ↔
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul a y) z))) ∧
    (∀ z : Log M, z.val <ₘ y.val →
      (bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul p y) z) ↔ z = w₀)) ∧
    (∀ a z : Log M, p.val ≤ₘ a.val →
      (bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul
          ((toTwoSortedL2 M).add a (toTwoSortedL2 M).one) y) z) ↔
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul a y) z))) := by
  have _ : M ⊨ basicTheory := s1_basic
  intro c F'
  have hge_shift (t : Log M) :
      bitM F' ((toTwoSortedL2 M).add c ((toTwoSortedL2 M).add y t)) ↔
        bitM F ((toTwoSortedL2 M).add c t) :=
    (bitM_mul_pow2_add_ge hr _).trans
      ((bitM_mul_pow2_add_ge (pow2M_lt_of_lt hw₀y) t).trans (hF ▸ bitM_mul_pow2_add_ge hr t).symm)
  refine ⟨fun a z hap hzy => (bitM_mul_pow2_add_lt (mul_add_lt_mul_of_lt hap hzy)).trans
      (hF ▸ bitM_mul_pow2_add_lt (mul_add_lt_mul_of_lt hap hzy)).symm,
    fun z hzy => (bitM_mul_pow2_add_ge hr z).trans
      ((bitM_mul_pow2_add_lt hzy).trans (bitM_pow2M w₀ z)),
    fun a z hpa => by
      obtain ⟨d, hd⟩ := s1_log_sub hpa
      have hRv : a.val *ₘ y.val +ₘ z.val = p.val *ₘ y.val +ₘ (d.val *ₘ y.val +ₘ z.val) := by
        rw [← hd, basic_mul_comm (p.val +ₘ d.val), basic_mul_add, basic_mul_comm y.val p.val,
          basic_mul_comm y.val d.val, basic_add_assoc]
      have hR : (toTwoSortedL2 M).add ((toTwoSortedL2 M).mul a y) z =
          (toTwoSortedL2 M).add c ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul d y) z) :=
        Subtype.ext hRv
      have hL : (toTwoSortedL2 M).add ((toTwoSortedL2 M).mul
          ((toTwoSortedL2 M).add a (toTwoSortedL2 M).one) y) z =
          (toTwoSortedL2 M).add c ((toTwoSortedL2 M).add y
            ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul d y) z)) := Subtype.ext (by
        change (a.val +ₘ o₀) *ₘ y.val +ₘ z.val =
          p.val *ₘ y.val +ₘ (y.val +ₘ (d.val *ₘ y.val +ₘ z.val))
        rw [basic_mul_comm (a.val +ₘ o₀), basic_add_one, basic_mul_succ, basic_mul_comm y.val,
          basic_add_comm (a.val *ₘ y.val), ← basic_add_assoc y.val (a.val *ₘ y.val) z.val, hRv,
          basic_add_assoc y.val (p.val *ₘ y.val), basic_add_comm y.val (p.val *ₘ y.val),
          ← basic_add_assoc (p.val *ₘ y.val)])
      rw [hL, hR, hge_shift]⟩

/-- Length bound for bit-matrix row insertion: if `|F| ≤ m · y` and `p ≤ m`, then the row-inserted
matrix `F'` has length `|F'| ≤ (m + 1) · y`. -/
theorem len_insertRow_le {F q r : M} {y m p w₀ : Log M} (hFlen : lenₘ F ≤ₘ m.val *ₘ y.val)
    (hpm : p.val ≤ₘ m.val) (hw₀y : w₀.val <ₘ y.val)
    (hr : r <ₘ pow2M ((toTwoSortedL2 M).mul p y))
    (hF : F = q *ₘ pow2M ((toTwoSortedL2 M).mul p y) +ₘ r) :
    lenₘ ((q *ₘ pow2M y +ₘ pow2M w₀) *ₘ pow2M ((toTwoSortedL2 M).mul p y) +ₘ r) ≤ₘ
      ((toTwoSortedL2 M).add m (toTwoSortedL2 M).one).val *ₘ y.val := by
  have _ : M ⊨ basicTheory := s1_basic
  let c := (toTwoSortedL2 M).mul p y
  let F' := (q *ₘ pow2M y +ₘ pow2M w₀) *ₘ pow2M c +ₘ r
  have hmy1 : (m.val +ₘ o₀) *ₘ y.val = m.val *ₘ y.val +ₘ y.val := by
    rw [basic_mul_comm, basic_add_one, basic_mul_succ, basic_mul_comm]
  exact len_le_of_bitM_bound (b := (toTwoSortedL2 M).mul
      ((toTwoSortedL2 M).add m (toTwoSortedL2 M).one) y) fun j hj => by
    rcases basic_le_total (R := fun _ => PEmpty) c.val j.val with hjc | hcj
    · exact basic_lt_of_le_of_lt (basic_le_trans hjc (basic_mul_le_mul hpm (basic_le_refl _)))
        (by change m.val *ₘ y.val <ₘ (m.val +ₘ o₀) *ₘ y.val
            rw [hmy1]
            simpa only [basic_add_zero] using basic_add_lt_add_left (c := m.val *ₘ y.val)
              (basic_lt_of_le_of_lt (basic_zero_le _) hw₀y))
    · obtain ⟨u, hu⟩ := s1_log_sub hcj
      by_cases huy : u.val <ₘ y.val
      · exact basic_lt_of_lt_of_le (hu ▸ mul_add_lt_mul_of_lt (basic_lt_succ_self p.val) huy)
          (basic_mul_le_mul (by
            change Sₘ p.val ≤ₘ m.val +ₘ o₀
            rw [← basic_add_one p.val]
            exact basic_add_le_add hpm (basic_le_refl o₀)) (basic_le_refl y.val))
      · have hyu : y.val ≤ₘ u.val := (basic_le_total (R := fun _ => PEmpty) y.val u.val).elim
          (fun h => (em (u.val = y.val)).elim (· ▸ basic_le_refl _)
            (fun e => absurd ⟨h, e⟩ huy)) id
        obtain ⟨t, ht⟩ := s1_log_sub hyu
        have hjeq : j = (toTwoSortedL2 M).add c ((toTwoSortedL2 M).add y t) :=
          Subtype.ext (hu.symm.trans (congrArg (c.val +ₘ ·) ht.symm))
        have hge := ((bitM_mul_pow2_add_ge hr _).trans
          ((bitM_mul_pow2_add_ge (pow2M_lt_of_lt hw₀y) t).trans
            (hF ▸ bitM_mul_pow2_add_ge hr t).symm)).mp (hjeq ▸ hj)
        have hlt := basic_lt_of_lt_of_le (bitM_lt_len F _ hge) hFlen
        change j.val <ₘ (m.val +ₘ o₀) *ₘ y.val
        rw [hmy1, basic_add_comm (m.val *ₘ y.val), ← hu, ← ht, basic_add_assoc,
          basic_add_comm c.val y.val, ← basic_add_assoc]
        exact basic_add_lt_add_left hlt

/-- `F` is a strictly increasing `m × y` bit-matrix enumeration of the bitset `X` below `y` in `M^#`
(witnessing cardinality `#X = m`). -/
@[expose] def IsSortedEnum (y m : Log M) (X F : M) : Prop :=
  lenₘ X ≤ₘ y.val ∧ lenₘ F ≤ₘ m.val *ₘ y.val ∧
  (∀ z : Log M, z.val <ₘ y.val →
    (bitM X z ↔ ∃ r : Log M, r.val <ₘ m.val ∧
      bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z))) ∧
  (∀ r : Log M, r.val <ₘ m.val → ∃ z : Log M, z.val <ₘ y.val ∧
    bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z)) ∧
  (∀ r : Log M, r.val <ₘ m.val → ∀ r' : Log M, r'.val <ₘ m.val →
    ∀ z₁ : Log M, z₁.val <ₘ y.val → ∀ z₂ : Log M, z₂.val <ₘ y.val →
      bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z₁) →
      bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r' y) z₂) →
      (r.val <ₘ r'.val → z₁.val <ₘ z₂.val) ∧ (r = r' → z₁ = z₂))

/-- The empty string `0` has a `0`-element sorted enumeration `0`. -/
theorem isSortedEnum_zero (y : Log M) : IsSortedEnum y (toTwoSortedL2 M).zero z₀ z₀ := by
  have _ : M ⊨ basicTheory := s1_basic
  refine ⟨?_, ?_,
    fun z _ => iff_of_false (bitM_zero z) fun ⟨r, hr, _⟩ =>
      (toTwoSortedTwoBasic M).not_lt_zero r ((toTwoSortedL2_lt_iff r _).mpr hr),
    fun r hr => absurd ((toTwoSortedL2_lt_iff r _).mpr hr) ((toTwoSortedTwoBasic M).not_lt_zero r),
    fun r hr => absurd ((toTwoSortedL2_lt_iff r _).mpr hr) ((toTwoSortedTwoBasic M).not_lt_zero r)⟩
  · rw [basic_len_zero]
    exact basic_zero_le _
  · rw [basic_len_zero]
    exact basic_zero_le _

/-- Strict cardinality bound: if `X` omits some `w₀ < y`, then its enumeration size satisfies
`m < y`. -/
theorem isSortedEnum_lt_bound {y m w₀ : Log M} {X F : M}
    (hw₀y : w₀.val <ₘ y.val) (hseq : IsSortedEnum y m X F) (hnXw₀ : ¬ bitM X w₀) :
    m.val <ₘ y.val := by
  have _ : M ⊨ basicTheory := s1_basic
  let vR : L2NumTerm [.num, .num, .num, .num, .num, .str] := .var (.there .here)
  let vY : L2NumTerm [.num, .num, .num, .num, .num, .str] := .var (.there (.there (.there .here)))
  let vW : L2NumTerm [.num, .num, .num, .num, .num, .str] :=
    .var (.there (.there (.there (.there .here))))
  let χ : BoundedFormula2 [.num, .num, .num, .num, .str] :=
    .imp (.ltNum (.var .here) (.var (.there .here)))
      (.bAllNum (.var (.there (.there .here)))
        (.imp (.bit (.there (.there (.there (.there (.there .here)))))
            (.add (.mul vR vY) (.var .here)))
          (.and (.leNum vR (.var .here))
            (.imp (.ltNum vW (.var .here)) (.ltNum vR (.var .here))))))
  let env : Env (Log M) M [.num, .num, .num, .str] :=
    ScopedEnv.cons m (ScopedEnv.cons y (ScopedEnv.cons w₀ (ScopedEnv.cons F ScopedEnv.empty)))
  have hreal (r : Log M) : χ.Realize (toTwoSortedL2 M) (ScopedEnv.cons r env) ↔
      (r.val <ₘ m.val → ∀ z : Log M, z.val <ₘ y.val →
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z) →
          r.val ≤ₘ z.val ∧ (w₀.val <ₘ z.val → r.val <ₘ z.val)) := by
    simp only [χ, vR, vY, vW, env, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here,
      toTwoSortedL2_lt_iff]
  have hge (r : Log M) (hrm : r.val <ₘ m.val) : ∀ z : Log M, z.val <ₘ y.val →
      bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z) →
        r.val ≤ₘ z.val ∧ (w₀.val <ₘ z.val → r.val <ₘ z.val) :=
    (hreal r).mp (toTwoSortedL2_sigmaIB_lind (i := 0) χ (by trivial) env r
      ((hreal _).mpr fun _ z _ _ =>
        ⟨basic_zero_le _, fun hw => basic_lt_of_le_of_lt (basic_zero_le _) hw⟩)
      (fun k _ ih => (hreal _).mpr fun hk1m z hzy hFz => by
        have hk1v : ((toTwoSortedL2 M).add k (toTwoSortedL2 M).one).val = Sₘ k.val :=
          basic_add_one k.val
        have hkm : k.val <ₘ m.val :=
          basic_lt_of_lt_of_le (hk1v ▸ basic_lt_succ_self k.val) hk1m.1
        obtain ⟨z₁, hz₁y, hFz₁⟩ := hseq.2.2.2.1 k hkm
        obtain ⟨hkz₁, hkw₁⟩ := (hreal k).mp ih hkm z₁ hz₁y hFz₁
        have hz₁z := (hseq.2.2.2.2 k hkm _ hk1m z₁ hz₁y z hzy hFz₁ hFz).1
          (hk1v.symm ▸ basic_lt_succ_self k.val)
        refine ⟨hk1v.symm ▸ (basic_lt_iff_succ_le _ _).mp (basic_lt_of_le_of_lt hkz₁ hz₁z),
          fun hwz => hk1v.symm ▸ ?_⟩
        have hne : z₁ ≠ w₀ := fun e => hnXw₀ ((hseq.2.2.1 w₀ hw₀y).mpr ⟨k, hkm, e ▸ hFz₁⟩)
        rcases basic_le_total (R := fun _ => PEmpty) w₀.val z₁.val with hz₁w | hwz₁
        · exact basic_lt_of_le_of_lt ((basic_lt_iff_succ_le _ _).mp
            (basic_lt_of_le_of_lt hkz₁ ⟨hz₁w, fun e => hne (Subtype.ext e)⟩)) hwz
        · exact basic_lt_of_le_of_lt ((basic_lt_iff_succ_le _ _).mp
            (hkw₁ ⟨hwz₁, fun e => hne (Subtype.ext e.symm)⟩)) hz₁z) ) hrm
  refine (basic_not_le_iff_lt _ _).mp fun hym => ?_
  obtain ⟨p, _, hp⟩ := (toTwoSortedTwoBasic M).b12 (x := y) fun e =>
    (basic_not_le_iff_lt _ _).mpr (congrArg Subtype.val e ▸ hw₀y) (basic_zero_le _)
  have hsp : Sₘ p.val = y.val := (basic_add_one p.val).symm.trans (congrArg Subtype.val hp)
  have hpm : p.val <ₘ m.val := basic_lt_of_lt_of_le (hsp ▸ basic_lt_succ_self p.val) hym
  obtain ⟨z, hzy, hFz⟩ := hseq.2.2.2.1 p hpm
  have hzp : z.val = p.val :=
    basic_le_antisymm (basic_le_of_lt_succ (hsp.symm ▸ hzy)) (hge p hpm z hzy hFz).1
  have hne : z ≠ w₀ := fun e => hnXw₀ ((hseq.2.2.1 w₀ hw₀y).mpr ⟨p, hpm, e ▸ hFz⟩)
  exact (basic_not_le_iff_lt _ _).mpr (hsp.symm ▸ hzy) ((basic_lt_iff_succ_le _ _).mp
    ((hge p hpm z hzy hFz).2 ⟨hzp.symm ▸ basic_le_of_lt_succ (hsp.symm ▸ hw₀y),
      fun e => hne (Subtype.ext e.symm)⟩))

/-- Insertion position in a sorted enumeration: finds `p ≤ m` partitioning values `< w₀` and
`> w₀`. -/
theorem isSortedEnum_find_pos {y m w₀ : Log M} {X F : M} (hw₀y : w₀.val <ₘ y.val)
    (hseq : IsSortedEnum y m X F) (hnXw₀ : ¬ bitM X w₀) :
    ∃ p : Log M, p.val ≤ₘ m.val ∧
      (∀ r : Log M, r.val <ₘ p.val → ∀ z : Log M, z.val <ₘ y.val →
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z) → z.val <ₘ w₀.val) ∧
      (∀ r : Log M, p.val ≤ₘ r.val → r.val <ₘ m.val → ∀ z : Log M, z.val <ₘ y.val →
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z) → w₀.val <ₘ z.val) := by
  have _ : M ⊨ basicTheory := s1_basic
  let χ : BoundedFormula2 [.num, .num, .num, .str] :=
    .bAllNum (.var .here) (.bAllNum (.var (.there (.there .here)))
      (.imp (.bit (.there (.there (.there (.there (.there .here)))))
          (.add (.mul (.var (.there .here)) (.var (.there (.there (.there .here))))) (.var .here)))
        (.ltNum (.var .here) (.var (.there (.there (.there (.there .here))))))))
  let env : Env (Log M) M [.num, .num, .str] :=
    ScopedEnv.cons y (ScopedEnv.cons w₀ (ScopedEnv.cons F ScopedEnv.empty))
  have hreal (p : Log M) : χ.Realize (toTwoSortedL2 M) (ScopedEnv.cons p env) ↔
      ∀ r : Log M, r.val <ₘ p.val → ∀ z : Log M, z.val <ₘ y.val →
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z) → z.val <ₘ w₀.val := by
    simp only [χ, env, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, toTwoSortedL2_lt_iff]
  obtain ⟨p, hpm, hχp, hmax⟩ := toTwoSortedL2_sigmaIB_lmax (i := 0) χ (by trivial) env m
    (basic_zero_le m.val) ((hreal _).mpr fun r hr =>
      absurd ((toTwoSortedL2_lt_iff r _).mpr hr) ((toTwoSortedTwoBasic M).not_lt_zero r))
  refine ⟨p, hpm, (hreal p).mp hχp, fun r hpr hrm z hzy hFz => ?_⟩
  have hp1m : ((toTwoSortedL2 M).add p (toTwoSortedL2 M).one).val ≤ₘ m.val := by
    change p.val +ₘ o₀ ≤ₘ m.val
    rw [basic_add_one]
    exact (basic_lt_iff_succ_le _ _).mp (basic_lt_of_le_of_lt hpr hrm)
  have hfail := hmax _ hp1m (by
    change p.val <ₘ p.val +ₘ o₀
    rw [basic_add_one]
    exact basic_lt_succ_self p.val)
  rw [hreal] at hfail
  push Not at hfail
  obtain ⟨r₀, hr₀, w₁, hw₁y, hFw₁, hnotlt⟩ := hfail
  have hr₀p : r₀ = p := Subtype.ext (basic_le_antisymm
    (basic_le_of_lt_succ (show r₀.val <ₘ Sₘ p.val by simpa only [basic_add_one] using hr₀))
    (Classical.byContradiction fun h =>
      hnotlt ((hreal p).mp hχp r₀ ((basic_not_le_iff_lt p.val r₀.val).mp h) w₁ hw₁y hFw₁)))
  subst hr₀p
  have hww₁ : w₀.val <ₘ w₁.val :=
    ⟨Classical.byContradiction fun h => hnotlt ((basic_not_le_iff_lt w₀.val w₁.val).mp h),
      fun e => hnXw₀ ((hseq.2.2.1 w₀ hw₀y).mpr
        ⟨r₀, basic_lt_of_le_of_lt hpr hrm, Subtype.ext e ▸ hFw₁⟩)⟩
  by_cases heq : r₀ = r
  · exact (hseq.2.2.2.2 r₀ (basic_lt_of_le_of_lt hpr hrm) r hrm w₁ hw₁y z hzy hFw₁ hFz).2 heq ▸ hww₁
  · exact basic_lt_of_lt_of_le hww₁
      ((hseq.2.2.2.2 r₀ (basic_lt_of_le_of_lt hpr hrm) r hrm w₁ hw₁y z hzy hFw₁ hFz).1
        ⟨hpr, fun e => heq (Subtype.ext e)⟩).1

omit hM in
private lemma succ_lt_succ_iff {a b : M} [M ⊨ basicTheory] : Sₘ a <ₘ Sₘ b ↔ a <ₘ b := by
  refine ⟨fun h => ⟨basic_le_of_lt_succ (basic_lt_of_le_of_lt (basic_le_succ_of_le
      (basic_le_refl _)) h), fun e => h.2 (congrArg Sₘ e)⟩,
    fun h => (basic_lt_iff_succ_le _ _).mpr ?_⟩
  rw [← basic_add_one (Sₘ a), ← basic_add_one b]
  exact basic_add_le_add ((basic_lt_iff_succ_le _ _).mp h) (basic_le_refl o₀)

private lemma isSortedEnum_insert_mono {y m p w₀ u v zu zv : Log M} {X F F' : M}
    (hseq : IsSortedEnum y m X F) (hpm : p.val ≤ₘ m.val)
    (hlo : ∀ r : Log M, r.val <ₘ p.val → ∀ z : Log M, z.val <ₘ y.val →
      bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z) → z.val <ₘ w₀.val)
    (hhi : ∀ r : Log M, p.val ≤ₘ r.val → r.val <ₘ m.val → ∀ z : Log M, z.val <ₘ y.val →
      bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul r y) z) → w₀.val <ₘ z.val)
    (hFlt : ∀ a z : Log M, a.val <ₘ p.val → z.val <ₘ y.val →
      (bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul a y) z) ↔
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul a y) z)))
    (hFeq : ∀ z : Log M, z.val <ₘ y.val →
      (bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul p y) z) ↔ z = w₀))
    (hFgt : ∀ a z : Log M, p.val ≤ₘ a.val →
      (bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul
          ((toTwoSortedL2 M).add a (toTwoSortedL2 M).one) y) z) ↔
        bitM F ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul a y) z)))
    (hu : u.val <ₘ ((toTwoSortedL2 M).add m (toTwoSortedL2 M).one).val)
    (hv : v.val <ₘ ((toTwoSortedL2 M).add m (toTwoSortedL2 M).one).val)
    (hzu : zu.val <ₘ y.val) (hzv : zv.val <ₘ y.val)
    (hFu : bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul u y) zu))
    (hFv : bitM F' ((toTwoSortedL2 M).add ((toTwoSortedL2 M).mul v y) zv))
    (huv : u.val <ₘ v.val) : zu.val <ₘ zv.val := by
  have _ : M ⊨ basicTheory := s1_basic
  have hltm (a₀ : Log M)
      (h : ((toTwoSortedL2 M).add a₀ (toTwoSortedL2 M).one).val <ₘ
        ((toTwoSortedL2 M).add m (toTwoSortedL2 M).one).val) :
      a₀.val <ₘ m.val := succ_lt_succ_iff.mp (by simpa only [basic_add_one] using h)
  have hsu := log_split_at u p
  have hsv := log_split_at v p
  rcases hsu with hup | rfl | ⟨u₀, hpu₀, rfl⟩ <;> rcases hsv with hvp | rfl | ⟨v₀, hpv₀, rfl⟩
  · exact (hseq.2.2.2.2 u (basic_lt_of_lt_of_le hup hpm) v (basic_lt_of_lt_of_le hvp hpm)
      zu hzu zv hzv ((hFlt u zu hup hzu).mp hFu) ((hFlt v zv hvp hzv).mp hFv)).1 huv
  · exact (hFeq zv hzv).mp hFv ▸ hlo u hup zu hzu ((hFlt u zu hup hzu).mp hFu)
  · exact basic_lt_of_lt_of_le (hlo u hup zu hzu ((hFlt u zu hup hzu).mp hFu))
      (hhi v₀ hpv₀ (hltm v₀ hv) zv hzv ((hFgt v₀ zv hpv₀).mp hFv)).1
  · exact absurd (basic_lt_of_lt_of_le huv hvp.1) (fun h => h.2 rfl)
  · exact absurd rfl huv.2
  · exact (hFeq zu hzu).mp hFu ▸ hhi v₀ hpv₀ (hltm v₀ hv) zv hzv ((hFgt v₀ zv hpv₀).mp hFv)
  · exact absurd (basic_lt_of_le_of_lt (basic_le_trans hpu₀ (basic_le_add_right _ _))
      (basic_lt_of_lt_of_le huv hvp.1)) (fun h => h.2 rfl)
  · exact absurd (show Sₘ u₀.val ≤ₘ v.val by simpa only [basic_add_one] using huv.1)
      ((basic_not_le_iff_lt (R := fun _ => PEmpty) (Sₘ u₀.val) v.val).mpr
        (basic_lt_of_le_of_lt hpu₀ (basic_lt_succ_self u₀.val)))
  · exact (hseq.2.2.2.2 u₀ (hltm u₀ hu) v₀ (hltm v₀ hv) zu hzu zv hzv
      ((hFgt u₀ zu hpu₀).mp hFu) ((hFgt v₀ zv hpv₀).mp hFv)).1
      (succ_lt_succ_iff.mp (by simpa only [basic_add_one] using huv))

/-- Inserting a fresh element `w₀ < y` into a sorted enumeration of `X` produces a sorted
enumeration of `X + 2^{w₀}` of size `m + 1`. -/
theorem isSortedEnum_insert {y m w₀ : Log M} {X F : M} (hw₀y : w₀.val <ₘ y.val)
    (hseq : IsSortedEnum y m X F) (hnXw₀ : ¬ bitM X w₀) :
    ∃ F' : M, IsSortedEnum y ((toTwoSortedL2 M).add m (toTwoSortedL2 M).one)
      (X +ₘ pow2M w₀) F' := by
  have _ : M ⊨ basicTheory := s1_basic
  let m1 := (toTwoSortedL2 M).add m (toTwoSortedL2 M).one
  obtain ⟨p, hpm, hlo, hhi⟩ := isSortedEnum_find_pos hw₀y hseq hnXw₀
  obtain ⟨q, _, r, hr, hF⟩ := s1_divMod_pow2 F ((toTwoSortedL2 M).mul p y)
  let F' := (q *ₘ pow2M y +ₘ pow2M w₀) *ₘ pow2M ((toTwoSortedL2 M).mul p y) +ₘ r
  have hF'len := len_insertRow_le hseq.2.1 hpm hw₀y hr hF
  obtain ⟨hFlt, hFeq, hFgt⟩ := bitM_insertRow hw₀y hr hF
  have hltm (a₀ : Log M) (h : ((toTwoSortedL2 M).add a₀ (toTwoSortedL2 M).one).val <ₘ m1.val) :
      a₀.val <ₘ m.val := succ_lt_succ_iff.mp (by simpa only [m1, basic_add_one] using h)
  refine ⟨F', len_add_pow2_le hseq.1 hw₀y hnXw₀, hF'len, fun z hzy => ?_, fun a ham1 => ?_,
    fun a₁ ha₁ a₂ ha₂ z₁ hz₁ z₂ hz₂ h1 h2 =>
      ⟨isSortedEnum_insert_mono hseq hpm hlo hhi hFlt hFeq hFgt ha₁ ha₂ hz₁ hz₂ h1 h2, fun e => by
      subst e
      rcases log_split_at a₁ p with hap | rfl | ⟨a₀, hpa₀, rfl⟩
      · exact (hseq.2.2.2.2 a₁ (basic_lt_of_lt_of_le hap hpm) a₁ (basic_lt_of_lt_of_le hap hpm)
          z₁ hz₁ z₂ hz₂ ((hFlt a₁ z₁ hap hz₁).mp h1) ((hFlt a₁ z₂ hap hz₂).mp h2)).2 rfl
      · exact ((hFeq z₁ hz₁).mp h1).trans ((hFeq z₂ hz₂).mp h2).symm
      · exact (hseq.2.2.2.2 a₀ (hltm a₀ ha₁) a₀ (hltm a₀ ha₂) z₁ hz₁ z₂ hz₂
          ((hFgt a₀ z₁ hpa₀).mp h1) ((hFgt a₀ z₂ hpa₀).mp h2)).2 rfl⟩⟩
  · rw [bitM_add_pow2 hnXw₀ z, hseq.2.2.1 z hzy]
    refine ⟨?_, fun ⟨a, ham1, hF'a⟩ => ?_⟩
    · rintro (⟨a, ham, hFa⟩ | rfl)
      · rcases log_split_at a p with hap | rfl | ⟨a₀, hpa₀, rfl⟩
        · exact ⟨a, basic_lt_of_lt_of_le ham (basic_le_add_right _ _), (hFlt a z hap hzy).mpr hFa⟩
        · exact ⟨_, succ_lt_succ_iff.mpr ham |> fun h => by simpa only [m1, basic_add_one] using h,
            (hFgt a z (basic_le_refl _)).mpr hFa⟩
        · exact ⟨_, succ_lt_succ_iff.mpr ham |> fun h => by simpa only [m1, basic_add_one] using h,
            (hFgt _ z (basic_le_trans hpa₀ (basic_le_add_right _ _))).mpr hFa⟩
      · exact ⟨p, basic_lt_of_le_of_lt hpm (by
            change m.val <ₘ m.val +ₘ o₀
            rw [basic_add_one]
            exact basic_lt_succ_self m.val), (hFeq z hzy).mpr rfl⟩
    · rcases log_split_at a p with hap | rfl | ⟨a₀, hpa₀, rfl⟩
      · exact Or.inl ⟨a, basic_lt_of_lt_of_le hap hpm, (hFlt a z hap hzy).mp hF'a⟩
      · exact Or.inr ((hFeq z hzy).mp hF'a)
      · exact Or.inl ⟨a₀, hltm a₀ ham1, (hFgt a₀ z hpa₀).mp hF'a⟩
  · rcases log_split_at a p with hap | rfl | ⟨a₀, hpa₀, rfl⟩
    · obtain ⟨z, hzy, hFz⟩ := hseq.2.2.2.1 a (basic_lt_of_lt_of_le hap hpm)
      exact ⟨z, hzy, (hFlt a z hap hzy).mpr hFz⟩
    · exact ⟨w₀, hw₀y, (hFeq w₀ hw₀y).mpr rfl⟩
    · obtain ⟨z, hzy, hFz⟩ := hseq.2.2.2.1 a₀ (hltm a₀ ham1)
      exact ⟨z, hzy, (hFgt a₀ z hpa₀).mpr hFz⟩

private def compShift {Δ : List Sort2} :
    {s : Sort2} → ScopedVar (.num :: Δ) s → ScopedVar (.num :: .str :: .str :: .num :: .num :: Δ) s
  | _, .here => .here
  | _, .there v => .there (.there (.there (.there (.there v))))

private def compSeqBody {Δ : List Sort2} (φ : BoundedFormula2 (.num :: Δ)) :
    BoundedFormula2 (.str :: .str :: .num :: .num :: Δ) :=
  let vF : ScopedVar (.str :: .str :: .num :: .num :: Δ) .str := .here
  let vX : ScopedVar (.str :: .str :: .num :: .num :: Δ) .str := .there .here
  let vM : L2NumTerm (.str :: .str :: .num :: .num :: Δ) := .var (.there (.there .here))
  let vY : L2NumTerm (.str :: .str :: .num :: .num :: Δ) := .var (.there (.there (.there .here)))
  let soundF := BoundedFormula2.bAllNum vY (.imp (.bit (.there vX) (.var .here)) (φ.ren compShift))
  let imgF := BoundedFormula2.bAllNum vY (.iff (.bit (.there vX) (.var .here))
    (.bExNum (vM.ren .there) (.bit (.there (.there vF))
      (.add (.mul (.var .here) ((vY.ren .there).ren .there)) (.var (.there .here))))))
  let totF := BoundedFormula2.bAllNum vM (.bExNum (vY.ren .there)
    (.bit (.there (.there vF))
      (.add (.mul (.var (.there .here)) ((vY.ren .there).ren .there)) (.var .here))))
  let vY4 := (((vY.ren .there).ren .there).ren .there).ren .there
  let vF4 := ScopedVar.there (.there (.there (.there vF)))
  let vR := L2NumTerm.var (.there (.there (.there .here)))
  let vR' := L2NumTerm.var (.there (.there .here))
  let vZ1 := L2NumTerm.var (.there .here)
  let vZ2 := L2NumTerm.var .here
  let monoF := BoundedFormula2.bAllNum vM (.bAllNum (vM.ren .there)
    (.bAllNum ((vY.ren .there).ren .there) (.bAllNum (((vY.ren .there).ren .there).ren .there)
      (.imp (.bit vF4 (.add (.mul vR vY4) vZ1)) (.imp (.bit vF4 (.add (.mul vR' vY4) vZ2))
        (.and (.imp (.ltNum vR vR') (.ltNum vZ1 vZ2))
          (.imp (.eqNum vR vR') (.eqNum vZ1 vZ2))))))))
  .and soundF (.and imgF (.and totF monoF))

private def compSeqFormula {Δ : List Sort2} (φ : BoundedFormula2 (.num :: Δ)) :
    BoundedFormula2 (.num :: .num :: Δ) :=
  .bExStr (.var (.there .here))
    (.bExStr (.mul (.var (.there .here)) (.var (.there (.there .here)))) (compSeqBody φ))

private lemma compSeqFormula_isSigmaB {i : ℕ} {Δ : List Sort2}
    {φ : BoundedFormula2 (.num :: Δ)} (hφ : φ.IsSigmaB (i + 1)) :
    (compSeqFormula φ).IsSigmaB (i + 1) := by
  have h0 : ∀ {Γ} (ψ : BoundedFormula2 Γ), ψ.IsSigma0B → ψ.IsSigmaB (i + 1) :=
    fun _ h => h.toSigmaB (i + 1)
  exact (BoundedFormula2.hasRank_bExStr_succ _).mpr ((BoundedFormula2.hasRank_bExStr_succ _).mpr
    ⟨⟨by trivial, hφ.ren _⟩, h0 _ (by trivial), h0 _ (by trivial), h0 _ (by trivial)⟩)

private lemma realize_compSeqFormula {Δ : List Sort2} {φ : BoundedFormula2 (.num :: Δ)}
    {ρ : Env (Log M) M Δ} {y m : Log M} :
    (compSeqFormula φ).Realize (toTwoSortedL2 M) (ScopedEnv.cons m (ScopedEnv.cons y ρ)) ↔
      ∃ X F : M, IsSortedEnum y m X F ∧
        ∀ z : Log M, z.val <ₘ y.val → bitM X z →
          φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons z ρ) := by
  simp only [compSeqFormula, compSeqBody, IsSortedEnum, BoundedFormula2.Realize,
    BoundedFormula2.realize_iff, BoundedFormula2.realize_ltNum, L2NumTerm.eval2,
    L2NumTerm.eval2_ren, env_cons_num_here, env_cons_num_there, env_cons_str_here,
    env_cons_str_there, BoundedFormula2.realize_ren, toTwoSortedL2_lt_iff]
  refine exists_congr fun X => ?_
  have hpull (X F : M) (z : Log M) :
      let ρ₁ : Env (Log M) M (.num :: .str :: .str :: .num :: .num :: Δ) :=
        ScopedEnv.cons z (ScopedEnv.cons F (ScopedEnv.cons X
          (ScopedEnv.cons m (ScopedEnv.cons y ρ))))
      let ρ₂ : Env (Log M) M (.num :: Δ) := ScopedEnv.cons z ρ
      ({ get := fun {i} v => ρ₁.get (compShift v) } : Env (Log M) M (.num :: Δ)) = ρ₂ := by
    intro ρ₁ ρ₂
    exact BoundedFormula2.envPull_eq (ρ₁ := ρ₁) compShift ρ₂ (fun v => by cases v <;> rfl)
  constructor
  · rintro ⟨hX, F, hF, hs, hi, ht, hm⟩
    exact ⟨F, ⟨hX, hF, hi, ht, hm⟩, fun z hzy hXz => hpull X F z ▸ hs z hzy hXz⟩
  · rintro ⟨F, ⟨hX, hF, hi, ht, hm⟩, hs⟩
    exact ⟨hX, F, hF, fun z hzy hXz => (hpull X F z).symm ▸ hs z hzy hXz, hi, ht, hm⟩

end SharpInductionAndBits

private theorem toTwoSortedVi_comp {i : ℕ} {M : Type u} [ls2Lang.Structure M]
    [hMi : M ⊨ s2Theory (i + 1)] [M ⊨ s2Theory 1] {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env (Log M) M Δ) (y : Log M) :
    ∃ X : M, (toTwoSortedL2 M).le ((toTwoSortedL2 M).len X) y ∧
      ∀ z : Log M, (toTwoSortedL2 M).bit X z ↔
        (toTwoSortedL2 M).lt z y ∧ φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons z ρ) := by
  have _ : M ⊨ basicTheory := s1_basic (M := M)
  have h0 : (compSeqFormula φ).Realize (toTwoSortedL2 M)
      (ScopedEnv.cons (toTwoSortedL2 M).zero (ScopedEnv.cons y ρ)) :=
    realize_compSeqFormula.mpr ⟨z₀, z₀, isSortedEnum_zero y, fun z _ h => absurd h (bitM_zero z)⟩
  obtain ⟨m, _, hφm, hmax⟩ := toTwoSortedL2_sigmaIB_lmax (M := M) (i := i)
    (compSeqFormula φ) (compSeqFormula_isSigmaB hφ) (ScopedEnv.cons y ρ) y
    (basic_zero_le y.val) h0
  obtain ⟨X, F, hseq, hsound⟩ := realize_compSeqFormula.mp hφm
  refine ⟨X, hseq.1, fun z => ⟨fun hXz => ?_, fun ⟨hzy, hφz⟩ => ?_⟩⟩
  · have hzy : z.val <ₘ y.val := basic_lt_of_lt_of_le (bitM_lt_len X z hXz) hseq.1
    exact ⟨(toTwoSortedL2_lt_iff z y).mpr hzy, hsound z hzy hXz⟩
  · exact Classical.byContradiction fun hnXz => by
      have hzlt : z.val <ₘ y.val := (toTwoSortedL2_lt_iff z y).mp hzy
      have hmlt := isSortedEnum_lt_bound hzlt hseq hnXz
      obtain ⟨F', hseq'⟩ := isSortedEnum_insert hzlt hseq hnXz
      exact hmax ((toTwoSortedL2 M).add m (toTwoSortedL2 M).one)
        (by
          change m.val +ₘ o₀ ≤ₘ y.val
          rw [basic_add_one]
          exact (basic_lt_iff_succ_le _ _).mp hmlt)
        (by
          change m.val <ₘ m.val +ₘ o₀
          rw [basic_add_one]
          exact basic_lt_succ_self m.val)
        (realize_compSeqFormula.mpr ⟨_, F', hseq', fun w hwy hXw =>
          ((bitM_add_pow2 hnXz w).mp hXw).elim (hsound w hwy) (· ▸ hφz)⟩)

/-- `M^#` models `V^{i+1}` (`2-BASIC + Σ_{i+1}ᴮ-COMP`) for every `M ⊨ S^{i+1}_2`
([CookNguyen2010], §8H Theorem 8.112). -/
@[expose] noncomputable def toTwoSortedVi (i : ℕ) (M : Type u) [ls2Lang.Structure M]
    [hMi : M ⊨ s2Theory (i + 1)] : ViModel.{u} (i + 1) :=
  haveI : M ⊨ s2Theory 1 := s2Theory_mono (Nat.succ_le_succ (Nat.zero_le i))
  { toTwoBasicModel := toTwoSortedTwoBasic M
    comp := fun {_} φ hφ ρ y => by exact toTwoSortedVi_comp (i := i) (M := M) φ hφ ρ y }

/-! ### 4. `Σ_{i+1}ᴮ-SIND` in `M^#` (`M^# ⊨ TV^{i+1}`) -/

/-- `Σ_{i+1}ᴮ-SIND` holds in `M^#` for every model `M ⊨ T^{i+1}_2`. -/
theorem toTwoSortedTVi_sind {i : ℕ} {M : Type u} [ls2Lang.Structure M]
    [hTi : M ⊨ t2Theory (i + 1)] [M ⊨ s2Theory 1] {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env (Log M) M Δ) (Y : M)
    (h0 : ∀ E : M, (toTwoSortedL2 M).len E = (toTwoSortedL2 M).zero →
      φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons E ρ))
    (hstep : ∀ X X' : M, (toTwoSortedL2 M).strLt X Y → (toTwoSortedL2 M).IsStrSucc X X' →
      φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons X ρ) →
      φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons X' ρ)) :
    φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons Y ρ) := by
  have _ : M ⊨ basicTheory := s1_basic (M := M)
  let vX : ls2Lang.Term ((Unit ⊕ Fin (Δ.length + 1)) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inl ()))
  let vY : ls2Lang.Term ((Unit ⊕ Fin (Δ.length + 1)) ⊕ Fin 0) := Term.var (Sum.inl (Sum.inr 0))
  let ctx : FlatCtx (.str :: Δ) (Unit ⊕ Fin (Δ.length + 1)) 0 :=
    { numVal := fun | .there x => ls2Len (Term.var (Sum.inl (Sum.inr (scopedVarIdx x).succ)))
      numWit := fun | .there x => Term.var (Sum.inl (Sum.inr (scopedVarIdx x).succ))
      strTerm := fun
        | .here => vX
        | .there X => Term.var (Sum.inl (Sum.inr (scopedVarIdx X).succ)) }
  let ψ : ls2Lang.Formula (Unit ⊕ Fin (Δ.length + 1)) := ls2LeBD vX vY ⟹ flatFormulaAux true ctx φ
  have hψ : SingleSorted.IsSigmaB (i + 1) ψ := .imp (.rel _ _)
    (by simpa using flatFormulaAux_hasBoundedRank φ true (i + 1) ctx hφ)
  have hok (X : M) : ctx.Ok (ScopedEnv.cons X ρ)
      (Sum.elim (fun _ => X) (Fin.cons Y (envToParams ρ))) Fin.elim0 := by
    refine ⟨fun x => ?_, fun Z => ?_⟩
    · cases x with
      | there x' =>
        fo_simp [ctx]
        rw [Fin.cons_succ, envToParams_num]
        exact ⟨rfl, basic_le_refl _⟩
    · cases Z with
      | here => rfl
      | there Z' =>
        fo_simp [ctx]
        exact (Fin.cons_succ _ _ _).trans (envToParams_str ρ Z')
  have hreal (X : M) : ψ.Realize (Sum.elim (fun _ => X) (Fin.cons Y (envToParams ρ))) ↔
      (leRel (R := fun _ => PEmpty) X Y → φ.Realize (toTwoSortedL2 M) (ScopedEnv.cons X ρ)) := by
    rw [Formula.Realize, show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _]
    fo_simp [ψ, vX, vY, realize_flatFormulaAux φ true ctx _ _ _ (hok X)]
    rw [Fin.cons_zero]
  have hind := (realize_indAxiom ψ).mp ((Theory.model_iff _).mp hTi _
    (Set.mem_union_right _ ⟨_, ψ, hψ, rfl⟩))
  refine ((hreal Y).mp (hind (Fin.cons Y (envToParams ρ))
    ((hreal (zVal (R := fun _ => PEmpty))).mpr fun _ =>
      h0 _ (Subtype.ext (basic_len_zero (R := fun _ => PEmpty))))
    (fun X ih => (hreal (sVal (R := fun _ => PEmpty) X)).mpr fun hsX => by
      have hXY := (basic_lt_iff_succ_le (R := fun _ => PEmpty) X Y).mpr hsX
      exact hstep X (sVal (R := fun _ => PEmpty) X) ((toTwoSortedL2_strLt_iff X Y).mpr hXY)
        ((toTwoSortedL2_isStrSucc_iff X _).mpr rfl) ((hreal X).mp ih hXY.1)) Y))
    (basic_le_refl Y)

/-- `M^#` models `TV^{i+1}` (`V^0 + Σ_{i+1}ᴮ-SIND`) for every `M ⊨ T^{i+1}_2`
([CookNguyen2010], §8H Theorem 8.112). -/
@[expose] noncomputable def toTwoSortedTVi (i : ℕ) (M : Type u) [ls2Lang.Structure M]
    [hTi : M ⊨ t2Theory (i + 1)] : TViModel.{u} (i + 1) :=
  haveI : M ⊨ s2Theory (i + 1) := t2Rel_models_s2Rel (R := fun _ => PEmpty)
  haveI : M ⊨ s2Theory 1 := s2Theory_mono (Nat.succ_le_succ (Nat.zero_le i))
  { toViModel :=
      { toTwoBasicModel := toTwoSortedTwoBasic M
        comp := (toTwoSortedVi i M).toV0Model.comp }
    sind := fun φ hφ ρ Y h0 hstep => toTwoSortedTVi_sind φ hφ ρ Y h0 hstep }

end

end Cslib.Logic.BoundedArithmetic.RSUV
