/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.Clean

/-!
# Weighted-twig potential and cleaner composition for `Γ = 25 / 16` shrinkage

Defines the twig counter `tw` and the clean-room rational two-weight twig potential
`μ(F) = 7 * L(F) + 2 * tw(F)` (after [Paterson and Zwick, Sections 2–3][PatersonZwick1993], which
uses a multi-weight linear program over small subformula configurations to reach
`Γ ≥ (5 - √3) / 2`, Theorem 3.1), proves the tight sandwich `7 * L ≤ μ ≤ 8 * L`, monotonicity of
`tw` and `μ` under cleaning and single-variable restriction, and cleaner composition laws for
binary gates.

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.tw`, `Cslib.Circuits.Boolean.PatersonZwick.twExt`: twig
  counts on NNF and extended formulas.
* `Cslib.Circuits.Boolean.PatersonZwick.mu`, `Cslib.Circuits.Boolean.PatersonZwick.muExt`:
  rational two-weight twig potential `7 * L + 2 * tw`.
* `Cslib.Circuits.Boolean.PatersonZwick.clCore`: cleaned core helper.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.seven_mul_le_mu_le_eight_mul`: `7 * L ≤ μ ≤ 8 * L`.
* `Cslib.Circuits.Boolean.PatersonZwick.muExt_cleanExt_le`,
  `Cslib.Circuits.Boolean.PatersonZwick.muExt_cleanRestrict1_le`: cleaning and clean restriction
  do not increase `μ`.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

/-! ## Leaf predicates, twig count `tw`, and weighted-twig potential `mu` -/

/-- Boolean test for literal leaves (`.var` or `.nvar`). -/
@[expose] def isLeaf {n : Nat} : NnfFormula n → Bool
  | .var _ => true
  | .nvar _ => true
  | .and _ _ => false
  | .or _ _ => false

theorem isLeaf_iff_leafVar? {n : Nat} (F : NnfFormula n) :
    isLeaf F = (leafVar? F).isSome := by
  cases F <;> rfl

theorem leafCount_eq_one_iff_isLeaf {n : Nat} (F : NnfFormula n) :
    F.leafCount = 1 ↔ isLeaf F = true := by
  cases F with
  | var _ => simp [NnfFormula.leafCount, isLeaf]
  | nvar _ => simp [NnfFormula.leafCount, isLeaf]
  | and l r =>
    have hl := nnfFormula_leafCount_pos l
    have hr := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount, isLeaf]
    exact ⟨fun h => by omega, fun h => Bool.noConfusion h⟩
  | or l r =>
    have hl := nnfFormula_leafCount_pos l
    have hr := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount, isLeaf]
    exact ⟨fun h => by omega, fun h => Bool.noConfusion h⟩

theorem two_le_leafCount_iff_not_isLeaf {n : Nat} (F : NnfFormula n) :
    2 ≤ F.leafCount ↔ isLeaf F = false := by
  have hpos := nnfFormula_leafCount_pos F
  have h1 := leafCount_eq_one_iff_isLeaf F
  cases hleaf : isLeaf F with
  | true =>
    have hL : F.leafCount = 1 := h1.mpr hleaf
    constructor
    · intro h; omega
    · intro h; exact absurd h (by decide)
  | false =>
    constructor
    · intro _; rfl
    · intro _
      apply Classical.byContradiction
      intro hlt
      have hL : F.leafCount = 1 := by omega
      have ht := h1.mp hL
      rw [hleaf] at ht
      exact Bool.noConfusion ht

/-- Number of twigs (binary gates whose two children are both literal leaves) in `F`. -/
@[expose] def tw {n : Nat} : NnfFormula n → Nat
  | .var _ => 0
  | .nvar _ => 0
  | .and l r => if isLeaf l && isLeaf r then 1 else tw l + tw r
  | .or l r => if isLeaf l && isLeaf r then 1 else tw l + tw r

/-- Twig count extended to `ExtFormula n` (`0` on constants). -/
@[expose] def twExt {n : Nat} : ExtFormula n → Nat
  | .const _ => 0
  | .core F => tw F

/-- Clean-room rational two-weight twig potential `μ(F) = 7 * L(F) + 2 * tw(F)` (leaf weight `7`,
twig weight `16`, after [Paterson and Zwick, Sections 2–3][PatersonZwick1993]). -/
@[expose] def mu {n : Nat} (F : NnfFormula n) : Nat :=
  7 * F.leafCount + 2 * tw F

/-- Extended potential `μ_ext(E)` (`0` on constants). -/
@[expose] def muExt {n : Nat} : ExtFormula n → Nat
  | .const _ => 0
  | .core F => mu F

theorem muExt_eq_seven_add_two_tw {n : Nat} (E : ExtFormula n) :
    muExt E = 7 * E.leafCount + 2 * twExt E := by
  cases E with
  | const _ => rfl
  | core F => rfl

theorem tw_pos_of_two_le_leafCount {n : Nat} :
    ∀ F : NnfFormula n, 2 ≤ F.leafCount → 1 ≤ tw F
  | .var _, h => by simp [NnfFormula.leafCount] at h
  | .nvar _, h => by simp [NnfFormula.leafCount] at h
  | .and l r, _ => by
    simp only [tw]
    by_cases hlr : (isLeaf l && isLeaf r) = true
    · simp [hlr]
    · simp only [hlr, Bool.false_eq_true, ite_false]
      have hl1 : isLeaf l = false ∨ isLeaf r = false := by
        cases hl : isLeaf l <;> cases hr : isLeaf r <;> simp_all
      cases hl1 with
      | inl hlf =>
        have h2 : 2 ≤ l.leafCount := (two_le_leafCount_iff_not_isLeaf l).mpr hlf
        have ih := tw_pos_of_two_le_leafCount l h2
        omega
      | inr hrf =>
        have h2 : 2 ≤ r.leafCount := (two_le_leafCount_iff_not_isLeaf r).mpr hrf
        have ih := tw_pos_of_two_le_leafCount r h2
        omega
  | .or l r, _ => by
    simp only [tw]
    by_cases hlr : (isLeaf l && isLeaf r) = true
    · simp [hlr]
    · simp only [hlr, Bool.false_eq_true, ite_false]
      have hl1 : isLeaf l = false ∨ isLeaf r = false := by
        cases hl : isLeaf l <;> cases hr : isLeaf r <;> simp_all
      cases hl1 with
      | inl hlf =>
        have h2 : 2 ≤ l.leafCount := (two_le_leafCount_iff_not_isLeaf l).mpr hlf
        have ih := tw_pos_of_two_le_leafCount l h2
        omega
      | inr hrf =>
        have h2 : 2 ≤ r.leafCount := (two_le_leafCount_iff_not_isLeaf r).mpr hrf
        have ih := tw_pos_of_two_le_leafCount r h2
        omega

theorem two_mul_tw_le_leafCount {n : Nat} :
    ∀ F : NnfFormula n, 2 * tw F ≤ F.leafCount
  | .var _ => by simp [tw, NnfFormula.leafCount]
  | .nvar _ => by simp [tw, NnfFormula.leafCount]
  | .and l r => by
    simp only [tw, NnfFormula.leafCount]
    by_cases hlr : (isLeaf l && isLeaf r) = true
    · simp only [hlr, ite_true]
      have hl := nnfFormula_leafCount_pos l
      have hr := nnfFormula_leafCount_pos r
      omega
    · simp only [hlr, Bool.false_eq_true, ite_false]
      have ihl := two_mul_tw_le_leafCount l
      have ihr := two_mul_tw_le_leafCount r
      omega
  | .or l r => by
    simp only [tw, NnfFormula.leafCount]
    by_cases hlr : (isLeaf l && isLeaf r) = true
    · simp only [hlr, ite_true]
      have hl := nnfFormula_leafCount_pos l
      have hr := nnfFormula_leafCount_pos r
      omega
    · simp only [hlr, Bool.false_eq_true, ite_false]
      have ihl := two_mul_tw_le_leafCount l
      have ihr := two_mul_tw_le_leafCount r
      omega

/-- Tight potential sandwich `7 * E.leafCount ≤ muExt E ≤ 8 * E.leafCount`. -/
theorem seven_mul_le_mu_le_eight_mul {n : Nat} (E : ExtFormula n) :
    7 * E.leafCount ≤ muExt E ∧ muExt E ≤ 8 * E.leafCount := by
  rw [muExt_eq_seven_add_two_tw]
  cases E with
  | const _ => simp [ExtFormula.leafCount, twExt]
  | core F =>
    have htw := two_mul_tw_le_leafCount F
    simp only [ExtFormula.leafCount, twExt]
    omega

theorem mu_ge_16_of_two_le {n : Nat} {F : NnfFormula n} (h : 2 ≤ F.leafCount) : 16 ≤ mu F := by
  have htw := tw_pos_of_two_le_leafCount F h
  unfold mu
  omega

theorem mu_leaf {n : Nat} {F : NnfFormula n} (h : isLeaf F = true) : mu F = 7 := by
  have hL : F.leafCount = 1 := (leafCount_eq_one_iff_isLeaf F).mpr h
  have htw : tw F = 0 := by cases F <;> simp [isLeaf] at h <;> rfl
  unfold mu
  rw [hL, htw]

theorem mu_twig {n : Nat} {l r : NnfFormula n} (hl : isLeaf l = true) (hr : isLeaf r = true) :
    mu (.and l r) = 16 ∧ mu (.or l r) = 16 := by
  have hLl := (leafCount_eq_one_iff_isLeaf l).mpr hl
  have hLr := (leafCount_eq_one_iff_isLeaf r).mpr hr
  simp only [mu, tw, hl, hr, Bool.and_self, ite_true, NnfFormula.leafCount, hLl, hLr]
  exact ⟨trivial, trivial⟩

theorem tw_eq_zero_of_isLeaf {n : Nat} {F : NnfFormula n} (h : isLeaf F = true) : tw F = 0 := by
  cases F <;> simp [isLeaf] at h <;> rfl

private theorem isLeaf_of_tw_le_zero {n : Nat} {F : NnfFormula n} (h : tw F ≤ 0) : isLeaf F =
  true := by
  apply Classical.byContradiction
  intro hnot
  have hfalse : isLeaf F = false := by cases hl : isLeaf F <;> simp_all
  have hpos := tw_pos_of_two_le_leafCount F ((two_le_leafCount_iff_not_isLeaf F).mpr hfalse)
  omega

private theorem twExt_mkAnd_le {n : Nat} (l r : NnfFormula n) (el er : ExtFormula n)
    (hl : twExt el ≤ tw l) (hr : twExt er ≤ tw r) :
    twExt (mkAnd el er) ≤ tw (.and l r) := by
  cases el with
  | const ca =>
    cases ca with
    | false => simp [mkAnd, twExt]
    | true =>
      simp only [mkAnd]
      simp only [tw]
      by_cases hlr : (isLeaf l && isLeaf r) = true
      · have hrl : isLeaf r = true := (Bool.and_eq_true _ _ |>.mp hlr).2
        have htwr : tw r = 0 := tw_eq_zero_of_isLeaf hrl
        rw [htwr] at hr
        simp only [hlr, ite_true]
        omega
      · simp only [hlr, Bool.false_eq_true, ite_false]
        omega
  | core l' =>
    cases er with
    | const cb =>
      cases cb with
      | false => simp [mkAnd, twExt]
      | true =>
        simp only [mkAnd, twExt] at hl ⊢
        simp only [tw]
        by_cases hlr : (isLeaf l && isLeaf r) = true
        · have hll : isLeaf l = true := (Bool.and_eq_true _ _ |>.mp hlr).1
          have htwl : tw l = 0 := tw_eq_zero_of_isLeaf hll
          rw [htwl] at hl
          simp only [hlr, ite_true]
          omega
        · simp only [hlr, Bool.false_eq_true, ite_false]
          omega
    | core r' =>
      simp only [mkAnd, twExt, tw] at hl hr ⊢
      by_cases hlr' : (isLeaf l' && isLeaf r') = true
      · simp only [hlr', ite_true]
        have hlpos := nnfFormula_leafCount_pos l
        have hrpos := nnfFormula_leafCount_pos r
        have h2 : 2 ≤ (NnfFormula.and l r).leafCount := by simp [NnfFormula.leafCount]; omega
        have htwpos := tw_pos_of_two_le_leafCount (.and l r) h2
        simpa [tw] using htwpos
      · simp only [hlr', Bool.false_eq_true, ite_false]
        by_cases hlr : (isLeaf l && isLeaf r) = true
        · exfalso
          have ⟨hll, hrl⟩ := Bool.and_eq_true _ _ |>.mp hlr
          rw [tw_eq_zero_of_isLeaf hll] at hl
          rw [tw_eq_zero_of_isLeaf hrl] at hr
          have hl' := isLeaf_of_tw_le_zero hl
          have hr' := isLeaf_of_tw_le_zero hr
          rw [hl', hr'] at hlr'
          exact hlr' rfl
        · simp only [hlr, Bool.false_eq_true, ite_false]
          omega

private theorem twExt_mkOr_le {n : Nat} (l r : NnfFormula n) (el er : ExtFormula n)
    (hl : twExt el ≤ tw l) (hr : twExt er ≤ tw r) :
    twExt (mkOr el er) ≤ tw (.or l r) := by
  cases el with
  | const ca =>
    cases ca with
    | true => simp [mkOr, twExt]
    | false =>
      simp only [mkOr]
      simp only [tw]
      by_cases hlr : (isLeaf l && isLeaf r) = true
      · have hrl : isLeaf r = true := (Bool.and_eq_true _ _ |>.mp hlr).2
        have htwr : tw r = 0 := tw_eq_zero_of_isLeaf hrl
        rw [htwr] at hr
        simp only [hlr, ite_true]
        omega
      · simp only [hlr, Bool.false_eq_true, ite_false]
        omega
  | core l' =>
    cases er with
    | const cb =>
      cases cb with
      | true => simp [mkOr, twExt]
      | false =>
        simp only [mkOr, twExt] at hl ⊢
        simp only [tw]
        by_cases hlr : (isLeaf l && isLeaf r) = true
        · have hll : isLeaf l = true := (Bool.and_eq_true _ _ |>.mp hlr).1
          have htwl : tw l = 0 := tw_eq_zero_of_isLeaf hll
          rw [htwl] at hl
          simp only [hlr, ite_true]
          omega
        · simp only [hlr, Bool.false_eq_true, ite_false]
          omega
    | core r' =>
      simp only [mkOr, twExt, tw] at hl hr ⊢
      by_cases hlr' : (isLeaf l' && isLeaf r') = true
      · simp only [hlr', ite_true]
        have hlpos := nnfFormula_leafCount_pos l
        have hrpos := nnfFormula_leafCount_pos r
        have h2 : 2 ≤ (NnfFormula.or l r).leafCount := by simp [NnfFormula.leafCount]; omega
        have htwpos := tw_pos_of_two_le_leafCount (.or l r) h2
        simpa [tw] using htwpos
      · simp only [hlr', Bool.false_eq_true, ite_false]
        by_cases hlr : (isLeaf l && isLeaf r) = true
        · exfalso
          have ⟨hll, hrl⟩ := Bool.and_eq_true _ _ |>.mp hlr
          rw [tw_eq_zero_of_isLeaf hll] at hl
          rw [tw_eq_zero_of_isLeaf hrl] at hr
          have hl' := isLeaf_of_tw_le_zero hl
          have hr' := isLeaf_of_tw_le_zero hr
          rw [hl', hr'] at hlr'
          exact hlr' rfl
        · simp only [hlr, Bool.false_eq_true, ite_false]
          omega

theorem twExt_restrict1_le {n : Nat} (i : Fin n) (b : Bool) :
    ∀ F : NnfFormula n, twExt (restrict1 i b F) ≤ tw F
  | .var j => by
    by_cases hji : j = i
    · subst hji; simp [restrict1_var_self, twExt]
    · have hocc : occurs i (.var j) = false := by
        simp only [occurs, decide_eq_false_iff_not]; exact fun h => hji h
      rw [restrict1_of_not_occurs i b (.var j) hocc]
      exact Nat.le_refl _
  | .nvar j => by
    by_cases hji : j = i
    · subst hji; simp [restrict1_nvar_self, twExt]
    · have hocc : occurs i (.nvar j) = false := by
        simp only [occurs, decide_eq_false_iff_not]; exact fun h => hji h
      rw [restrict1_of_not_occurs i b (.nvar j) hocc]
      exact Nat.le_refl _
  | .and l r => by
    rw [restrict1_and]
    exact twExt_mkAnd_le l r _ _ (twExt_restrict1_le i b l) (twExt_restrict1_le i b r)
  | .or l r => by
    rw [restrict1_or]
    exact twExt_mkOr_le l r _ _ (twExt_restrict1_le i b l) (twExt_restrict1_le i b r)

private theorem twExt_extApply_le {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (E : ExtFormula n) (hE : E.leafCount ≤ f) : twExt (extApply cl E) ≤ twExt E := by
  cases E with
  | const _ => exact Nat.le_refl 0
  | core G => exact hcl G hE

private theorem twExt_fixAndCore_le {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f) :
    twExt (fixAndCore cl l r) ≤ tw (.and l r) := by
  unfold fixAndCore
  cases hsl : leafSat? l with
  | some p =>
    obtain ⟨a, v⟩ := p
    dsimp only
    cases hocc : occurs a r with
    | true =>
      simp only [ite_true]
      have hr1 := twExt_restrict1_le a v r
      have hcl1 := twExt_extApply_le cl f hcl (restrict1 a v r)
        (Nat.le_trans (restrict1_leafCount_le a v r) hrf)
      exact twExt_mkAnd_le l r (.core l) _ (Nat.le_refl _) (Nat.le_trans hcl1 hr1)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Nat.le_refl _
  | none =>
    dsimp only
    cases hsr : leafSat? r with
    | some p =>
      obtain ⟨a, v⟩ := p
      dsimp only
      cases hocc : occurs a l with
      | true =>
        simp only [ite_true]
        have hl1 := twExt_restrict1_le a v l
        have hcl1 := twExt_extApply_le cl f hcl (restrict1 a v l)
          (Nat.le_trans (restrict1_leafCount_le a v l) hlf)
        exact twExt_mkAnd_le l r _ (.core r) (Nat.le_trans hcl1 hl1) (Nat.le_refl _)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Nat.le_refl _
    | none =>
      dsimp only
      exact Nat.le_refl _

private theorem twExt_fixOrCore_le {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f) :
    twExt (fixOrCore cl l r) ≤ tw (.or l r) := by
  unfold fixOrCore
  cases hsl : leafSat? l with
  | some p =>
    obtain ⟨a, v⟩ := p
    dsimp only
    cases hocc : occurs a r with
    | true =>
      simp only [ite_true]
      have hr1 := twExt_restrict1_le a (!v) r
      have hcl1 := twExt_extApply_le cl f hcl (restrict1 a (!v) r)
        (Nat.le_trans (restrict1_leafCount_le a (!v) r) hrf)
      exact twExt_mkOr_le l r (.core l) _ (Nat.le_refl _) (Nat.le_trans hcl1 hr1)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Nat.le_refl _
  | none =>
    dsimp only
    cases hsr : leafSat? r with
    | some p =>
      obtain ⟨a, v⟩ := p
      dsimp only
      cases hocc : occurs a l with
      | true =>
        simp only [ite_true]
        have hl1 := twExt_restrict1_le a (!v) l
        have hcl1 := twExt_extApply_le cl f hcl (restrict1 a (!v) l)
          (Nat.le_trans (restrict1_leafCount_le a (!v) l) hlf)
        exact twExt_mkOr_le l r _ (.core r) (Nat.le_trans hcl1 hl1) (Nat.le_refl _)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Nat.le_refl _
    | none =>
      dsimp only
      exact Nat.le_refl _

private theorem twExt_fixAnd_le {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n)
    (hel : twExt el ≤ tw l ∧ el.leafCount ≤ l.leafCount)
    (her : twExt er ≤ tw r ∧ er.leafCount ≤ r.leafCount) :
    twExt (fixAnd cl el er) ≤ tw (.and l r) := by
  cases el with
  | const ca => exact twExt_mkAnd_le l r (.const ca) er hel.1 her.1
  | core l' =>
    cases er with
    | const cb => exact twExt_mkAnd_le l r (.core l') (.const cb) hel.1 her.1
    | core r' =>
      have hl' : l'.leafCount ≤ f := Nat.le_trans hel.2 hlf
      have hr' : r'.leafCount ≤ f := Nat.le_trans her.2 hrf
      have hcore := twExt_fixAndCore_le cl f hcl l' r' hl' hr'
      have hgate := twExt_mkAnd_le l r (.core l') (.core r') hel.1 her.1
      simp only [mkAnd, twExt] at hgate
      exact Nat.le_trans hcore hgate

private theorem twExt_fixOr_le {n : Nat} (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → twExt (cl G) ≤ tw G)
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n)
    (hel : twExt el ≤ tw l ∧ el.leafCount ≤ l.leafCount)
    (her : twExt er ≤ tw r ∧ er.leafCount ≤ r.leafCount) :
    twExt (fixOr cl el er) ≤ tw (.or l r) := by
  cases el with
  | const ca => exact twExt_mkOr_le l r (.const ca) er hel.1 her.1
  | core l' =>
    cases er with
    | const cb => exact twExt_mkOr_le l r (.core l') (.const cb) hel.1 her.1
    | core r' =>
      have hl' : l'.leafCount ≤ f := Nat.le_trans hel.2 hlf
      have hr' : r'.leafCount ≤ f := Nat.le_trans her.2 hrf
      have hcore := twExt_fixOrCore_le cl f hcl l' r' hl' hr'
      have hgate := twExt_mkOr_le l r (.core l') (.core r') hel.1 her.1
      simp only [mkOr, twExt] at hgate
      exact Nat.le_trans hcore hgate

private theorem twExt_cleanFuel_le {n : Nat} :
    ∀ (f : Nat) (G : NnfFormula n), G.leafCount ≤ f → twExt (cleanFuel f G) ≤ tw G := by
  intro f
  induction f with
  | zero =>
    intro G hG
    have := nnfFormula_leafCount_pos G
    omega
  | succ f ih =>
    intro G hG
    cases G with
    | var i => simp [cleanFuel, twExt]
    | nvar i => simp [cleanFuel, twExt]
    | and l r =>
      have hl1 := nnfFormula_leafCount_pos l
      have hr1 := nnfFormula_leafCount_pos r
      have hG' : l.leafCount + r.leafCount ≤ f + 1 := hG
      have hspecL := (cleanFuel_spec f l (by omega)).1.2.1
      have hspecR := (cleanFuel_spec f r (by omega)).1.2.1
      exact twExt_fixAnd_le (cleanFuel f) f ih l r (by omega) (by omega) _ _
        ⟨ih l (by omega), hspecL⟩ ⟨ih r (by omega), hspecR⟩
    | or l r =>
      have hl1 := nnfFormula_leafCount_pos l
      have hr1 := nnfFormula_leafCount_pos r
      have hG' : l.leafCount + r.leafCount ≤ f + 1 := hG
      have hspecL := (cleanFuel_spec f l (by omega)).1.2.1
      have hspecR := (cleanFuel_spec f r (by omega)).1.2.1
      exact twExt_fixOr_le (cleanFuel f) f ih l r (by omega) (by omega) _ _
        ⟨ih l (by omega), hspecL⟩ ⟨ih r (by omega), hspecR⟩

/-- Cleaning does not increase twig count `twExt`. -/
theorem twExt_cleanExt_le {n : Nat} (E : ExtFormula n) :
    twExt (cleanExt E) ≤ twExt E := by
  cases E with
  | const _ => exact Nat.le_refl 0
  | core G => exact twExt_cleanFuel_le G.leafCount G (Nat.le_refl _)

/-- Cleaning does not increase potential `muExt`. -/
theorem muExt_cleanExt_le {n : Nat} (E : ExtFormula n) :
    muExt (cleanExt E) ≤ muExt E := by
  rw [muExt_eq_seven_add_two_tw, muExt_eq_seven_add_two_tw]
  have hL : (cleanExt E).leafCount ≤ E.leafCount := (cleanExt_spec E).1.2.1
  have htw : twExt (cleanExt E) ≤ twExt E := twExt_cleanExt_le E
  omega

private theorem muExt_restrictExt_le {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) :
    muExt (restrictExt i b E) ≤ muExt E := by
  rw [muExt_eq_seven_add_two_tw, muExt_eq_seven_add_two_tw]
  have hL : (restrictExt i b E).leafCount ≤ E.leafCount := restrictExt_leafCount_le i b E
  have htw : twExt (restrictExt i b E) ≤ twExt E := by
    cases E with
    | const _ => exact Nat.le_refl 0
    | core G => exact twExt_restrict1_le i b G
  omega

/-- Single-variable clean restriction does not increase potential `muExt`. -/
theorem muExt_cleanRestrict1_le {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) :
    muExt (cleanRestrict1 i b E) ≤ muExt E :=
  Nat.le_trans (muExt_cleanExt_le (restrictExt i b E)) (muExt_restrictExt_le i b E)

/-! ## Cleaner fuel invariance and binary-gate restriction identities -/

theorem restrict1_leafCount_lt_of_occurs {n : Nat} (i : Fin n) (b : Bool) :
    ∀ F : NnfFormula n, occurs i F = true → (restrict1 i b F).leafCount < F.leafCount
  | .var j, h => by
    have hji : j = i := of_decide_eq_true h
    subst hji
    simp [restrict1_var_self, ExtFormula.leafCount, NnfFormula.leafCount]
  | .nvar j, h => by
    have hji : j = i := of_decide_eq_true h
    subst hji
    simp [restrict1_nvar_self, ExtFormula.leafCount, NnfFormula.leafCount]
  | .and l r, h => by
    simp only [occurs, Bool.or_eq_true] at h
    rw [restrict1_and]
    have hmk := mkAnd_leafCount_le (restrict1 i b l) (restrict1 i b r)
    have hl := restrict1_leafCount_le i b l
    have hr := restrict1_leafCount_le i b r
    simp only [NnfFormula.leafCount]
    cases h with
    | inl h1 =>
      have hlt := restrict1_leafCount_lt_of_occurs i b l h1
      omega
    | inr h2 =>
      have hlt := restrict1_leafCount_lt_of_occurs i b r h2
      omega
  | .or l r, h => by
    simp only [occurs, Bool.or_eq_true] at h
    rw [restrict1_or]
    have hmk := mkOr_leafCount_le (restrict1 i b l) (restrict1 i b r)
    have hl := restrict1_leafCount_le i b l
    have hr := restrict1_leafCount_le i b r
    simp only [NnfFormula.leafCount]
    cases h with
    | inl h1 =>
      have hlt := restrict1_leafCount_lt_of_occurs i b l h1
      omega
    | inr h2 =>
      have hlt := restrict1_leafCount_lt_of_occurs i b r h2
      omega

private theorem cleanFuel_eq_cleanFuel {n : Nat} :
    ∀ (f1 f2 : Nat) (G : NnfFormula n), G.leafCount ≤ f1 → G.leafCount ≤ f2 →
      cleanFuel f1 G = cleanFuel f2 G := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 G h1 _
    have := nnfFormula_leafCount_pos G
    omega
  | succ f1 ih =>
    intro f2 G h1 h2
    cases f2 with
    | zero =>
      have := nnfFormula_leafCount_pos G
      omega
    | succ f2 =>
      cases G with
      | var i => rfl
      | nvar i => rfl
      | and l r =>
        have hlpos := nnfFormula_leafCount_pos l
        have hrpos := nnfFormula_leafCount_pos r
        have hG1 : l.leafCount + r.leafCount ≤ f1 + 1 := h1
        have hG2 : l.leafCount + r.leafCount ≤ f2 + 1 := h2
        have hL := ih f2 l (by omega) (by omega)
        have hR := ih f2 r (by omega) (by omega)
        simp only [cleanFuel]
        rw [hL, hR]
        cases hcl : cleanFuel f2 l with
        | const _ => rfl
        | core l' =>
          cases hcr : cleanFuel f2 r with
          | const _ => rfl
          | core r' =>
            have hl' : l'.leafCount ≤ l.leafCount := by
              have hs := (cleanFuel_spec f2 l (by omega)).1.2.1
              rw [hcl] at hs
              exact hs
            have hr' : r'.leafCount ≤ r.leafCount := by
              have hs := (cleanFuel_spec f2 r (by omega)).1.2.1
              rw [hcr] at hs
              exact hs
            simp only [fixAnd, fixAndCore]
            cases leafSat? l' with
            | some p =>
              obtain ⟨a, v⟩ := p
              dsimp only
              by_cases hocc : occurs a r' = true
              · simp only [hocc, ite_true]
                congr 1
                cases hres : restrict1 a v r' with
                | const _ => rfl
                | core r'' =>
                  have hr'' : r''.leafCount ≤ r'.leafCount := by
                    have hle := restrict1_leafCount_le a v r'
                    rw [hres] at hle
                    exact hle
                  exact ih f2 r'' (by omega) (by omega)
              · have hocc' : occurs a r' = false := by cases ho : occurs a r' <;> simp_all
                simp [hocc']
            | none =>
              dsimp only
              cases leafSat? r' with
              | some p =>
                obtain ⟨a, v⟩ := p
                dsimp only
                by_cases hocc : occurs a l' = true
                · simp only [hocc, ite_true]
                  congr 1
                  cases hres : restrict1 a v l' with
                  | const _ => rfl
                  | core l'' =>
                    have hl'' : l''.leafCount ≤ l'.leafCount := by
                      have hle := restrict1_leafCount_le a v l'
                      rw [hres] at hle
                      exact hle
                    exact ih f2 l'' (by omega) (by omega)
                · have hocc' : occurs a l' = false := by cases ho : occurs a l' <;> simp_all
                  simp [hocc']
              | none => rfl
      | or l r =>
        have hlpos := nnfFormula_leafCount_pos l
        have hrpos := nnfFormula_leafCount_pos r
        have hG1 : l.leafCount + r.leafCount ≤ f1 + 1 := h1
        have hG2 : l.leafCount + r.leafCount ≤ f2 + 1 := h2
        have hL := ih f2 l (by omega) (by omega)
        have hR := ih f2 r (by omega) (by omega)
        simp only [cleanFuel]
        rw [hL, hR]
        cases hcl : cleanFuel f2 l with
        | const _ => rfl
        | core l' =>
          cases hcr : cleanFuel f2 r with
          | const _ => rfl
          | core r' =>
            have hl' : l'.leafCount ≤ l.leafCount := by
              have hs := (cleanFuel_spec f2 l (by omega)).1.2.1
              rw [hcl] at hs
              exact hs
            have hr' : r'.leafCount ≤ r.leafCount := by
              have hs := (cleanFuel_spec f2 r (by omega)).1.2.1
              rw [hcr] at hs
              exact hs
            simp only [fixOr, fixOrCore]
            cases leafSat? l' with
            | some p =>
              obtain ⟨a, v⟩ := p
              dsimp only
              by_cases hocc : occurs a r' = true
              · simp only [hocc, ite_true]
                congr 1
                cases hres : restrict1 a (!v) r' with
                | const _ => rfl
                | core r'' =>
                  have hr'' : r''.leafCount ≤ r'.leafCount := by
                    have hle := restrict1_leafCount_le a (!v) r'
                    rw [hres] at hle
                    exact hle
                  exact ih f2 r'' (by omega) (by omega)
              · have hocc' : occurs a r' = false := by cases ho : occurs a r' <;> simp_all
                simp [hocc']
            | none =>
              dsimp only
              cases leafSat? r' with
              | some p =>
                obtain ⟨a, v⟩ := p
                dsimp only
                by_cases hocc : occurs a l' = true
                · simp only [hocc, ite_true]
                  congr 1
                  cases hres : restrict1 a (!v) l' with
                  | const _ => rfl
                  | core l'' =>
                    have hl'' : l''.leafCount ≤ l'.leafCount := by
                      have hle := restrict1_leafCount_le a (!v) l'
                      rw [hres] at hle
                      exact hle
                    exact ih f2 l'' (by omega) (by omega)
                · have hocc' : occurs a l' = false := by cases ho : occurs a l' <;> simp_all
                  simp [hocc']
              | none => rfl

private theorem cleanFuel_eq_cleanExt {n : Nat} (f : Nat) (G : NnfFormula n) (hf : G.leafCount ≤
  f) :
    cleanFuel f G = cleanExt (.core G) :=
  cleanFuel_eq_cleanFuel f G.leafCount G hf (Nat.le_refl _)

/-- Core cleaner function for `ExtFormula` construction. -/
def clCore {n : Nat} (G : NnfFormula n) : ExtFormula n := cleanExt (.core G)

theorem cleanExt_of_isClean {n : Nat} (G : NnfFormula n) (hc : IsClean G) :
    cleanExt (.core G) = .core G := by
  induction G with
  | var _ => rfl
  | nvar _ => rfl
  | and l r ihl ihr =>
    obtain ⟨hlc, hrc, hsib⟩ := hc
    have hlpos := nnfFormula_leafCount_pos l
    have hrpos := nnfFormula_leafCount_pos r
    have hl_eq : cleanFuel (l.leafCount + r.leafCount - 1) l = .core l := by
      rw [cleanFuel_eq_cleanExt _ l (by omega)]; exact ihl hlc
    have hr_eq : cleanFuel (l.leafCount + r.leafCount - 1) r = .core r := by
      rw [cleanFuel_eq_cleanExt _ r (by omega)]; exact ihr hrc
    change cleanFuel (l.leafCount + r.leafCount) (.and l r) = .core (.and l r)
    have hpos : ∃ f, l.leafCount + r.leafCount = f + 1 := ⟨l.leafCount + r.leafCount - 1, by omega⟩
    obtain ⟨f, hf⟩ := hpos
    rw [hf, cleanFuel]
    have hf' : f = l.leafCount + r.leafCount - 1 := by omega
    rw [hf', hl_eq, hr_eq]
    simp only [fixAnd, fixAndCore]
    cases hsl : leafSat? l with
    | some p =>
      obtain ⟨a, v⟩ := p
      have hocc : occurs a r = false := hsib.1 a (leafVar?_of_leafSat? hsl)
      simp [hocc]
    | none =>
      cases hsr : leafSat? r with
      | some p =>
        obtain ⟨a, v⟩ := p
        have hocc : occurs a l = false := hsib.2 a (leafVar?_of_leafSat? hsr)
        simp [hocc]
      | none => rfl
  | or l r ihl ihr =>
    obtain ⟨hlc, hrc, hsib⟩ := hc
    have hlpos := nnfFormula_leafCount_pos l
    have hrpos := nnfFormula_leafCount_pos r
    have hl_eq : cleanFuel (l.leafCount + r.leafCount - 1) l = .core l := by
      rw [cleanFuel_eq_cleanExt _ l (by omega)]; exact ihl hlc
    have hr_eq : cleanFuel (l.leafCount + r.leafCount - 1) r = .core r := by
      rw [cleanFuel_eq_cleanExt _ r (by omega)]; exact ihr hrc
    change cleanFuel (l.leafCount + r.leafCount) (.or l r) = .core (.or l r)
    have hpos : ∃ f, l.leafCount + r.leafCount = f + 1 := ⟨l.leafCount + r.leafCount - 1, by omega⟩
    obtain ⟨f, hf⟩ := hpos
    rw [hf, cleanFuel]
    have hf' : f = l.leafCount + r.leafCount - 1 := by omega
    rw [hf', hl_eq, hr_eq]
    simp only [fixOr, fixOrCore]
    cases hsl : leafSat? l with
    | some p =>
      obtain ⟨a, v⟩ := p
      have hocc : occurs a r = false := hsib.1 a (leafVar?_of_leafSat? hsl)
      simp [hocc]
    | none =>
      cases hsr : leafSat? r with
      | some p =>
        obtain ⟨a, v⟩ := p
        have hocc : occurs a l = false := hsib.2 a (leafVar?_of_leafSat? hsr)
        simp [hocc]
      | none => rfl

theorem extApply_clCore {n : Nat} (E : ExtFormula n) :
    extApply (clCore (n := n)) E = cleanExt E := by
  cases E with
  | const _ => rfl
  | core _ => rfl

private theorem fixAnd_clCore_eq_cleanExt {n : Nat} (El Er : ExtFormula n) :
    fixAnd (clCore (n := n)) (cleanExt El) (cleanExt Er) =
      cleanExt (mkAnd El Er) := by
  cases El with
  | const ca =>
    cases ca with
    | false => rfl
    | true =>
      simp only [cleanExt, mkAnd, fixAnd]
  | core l0 =>
    cases Er with
    | const cb =>
      cases cb with
      | false =>
        simp only [cleanExt, mkAnd, fixAnd]
        cases cleanFuel l0.leafCount l0 with
        | const b => cases b <;> rfl
        | core G => rfl
      | true =>
        simp only [cleanExt, mkAnd, fixAnd]
        cases cleanFuel l0.leafCount l0 with
        | const b => cases b <;> rfl
        | core G => rfl
    | core r0 =>
      simp only [mkAnd]
      have hlpos := nnfFormula_leafCount_pos l0
      have hrpos := nnfFormula_leafCount_pos r0
      have hf : l0.leafCount + r0.leafCount = (l0.leafCount + r0.leafCount - 1) + 1 := by omega
      change _ = cleanFuel (l0.leafCount + r0.leafCount) (.and l0 r0)
      rw [hf, cleanFuel]
      let f := l0.leafCount + r0.leafCount - 1
      have hfl : cleanFuel f l0 = cleanExt (.core l0) := cleanFuel_eq_cleanExt f l0 (by omega)
      have hfr : cleanFuel f r0 = cleanExt (.core r0) := cleanFuel_eq_cleanExt f r0 (by omega)
      rw [hfl, hfr]
      cases hcl : cleanExt (.core l0) with
      | const ca => cases ca <;> rfl
      | core l' =>
        cases hcr : cleanExt (.core r0) with
        | const cb => cases cb <;> rfl
        | core r' =>
          have hl' : l'.leafCount ≤ l0.leafCount := by
            have hs := (cleanExt_spec (.core l0)).1.2.1; rw [hcl] at hs; exact hs
          have hr' : r'.leafCount ≤ r0.leafCount := by
            have hs := (cleanExt_spec (.core r0)).1.2.1; rw [hcr] at hs; exact hs
          simp only [fixAnd, fixAndCore]
          cases leafSat? l' with
          | some p =>
            obtain ⟨a, v⟩ := p
            dsimp only
            by_cases hocc : occurs a r' = true
            · simp only [hocc, ite_true, extApply_clCore]
              congr 1
              cases hres : restrict1 a v r' with
              | const _ => rfl
              | core r'' =>
                have hr'' : r''.leafCount ≤ r'.leafCount := by
                  have hle := restrict1_leafCount_le a v r'; rw [hres] at hle; exact hle
                exact (cleanFuel_eq_cleanExt f r'' (by omega)).symm
            · have hocc' : occurs a r' = false := by cases ho : occurs a r' <;> simp_all
              simp [hocc']
          | none =>
            dsimp only
            cases leafSat? r' with
            | some p =>
              obtain ⟨a, v⟩ := p
              dsimp only
              by_cases hocc : occurs a l' = true
              · simp only [hocc, ite_true, extApply_clCore]
                congr 1
                cases hres : restrict1 a v l' with
                | const _ => rfl
                | core l'' =>
                  have hl'' : l''.leafCount ≤ l'.leafCount := by
                    have hle := restrict1_leafCount_le a v l'; rw [hres] at hle; exact hle
                  exact (cleanFuel_eq_cleanExt f l'' (by omega)).symm
              · have hocc' : occurs a l' = false := by cases ho : occurs a l' <;> simp_all
                simp [hocc']
            | none => rfl

private theorem fixOr_clCore_eq_cleanExt {n : Nat} (El Er : ExtFormula n) :
    fixOr (clCore (n := n)) (cleanExt El) (cleanExt Er) =
      cleanExt (mkOr El Er) := by
  cases El with
  | const ca =>
    cases ca with
    | true => rfl
    | false =>
      simp only [cleanExt, mkOr, fixOr]
  | core l0 =>
    cases Er with
    | const cb =>
      cases cb with
      | true =>
        simp only [cleanExt, mkOr, fixOr]
        cases cleanFuel l0.leafCount l0 with
        | const b => cases b <;> rfl
        | core G => rfl
      | false =>
        simp only [cleanExt, mkOr, fixOr]
        cases cleanFuel l0.leafCount l0 with
        | const b => cases b <;> rfl
        | core G => rfl
    | core r0 =>
      simp only [mkOr]
      have hlpos := nnfFormula_leafCount_pos l0
      have hrpos := nnfFormula_leafCount_pos r0
      have hf : l0.leafCount + r0.leafCount = (l0.leafCount + r0.leafCount - 1) + 1 := by omega
      change _ = cleanFuel (l0.leafCount + r0.leafCount) (.or l0 r0)
      rw [hf, cleanFuel]
      let f := l0.leafCount + r0.leafCount - 1
      have hfl : cleanFuel f l0 = cleanExt (.core l0) := cleanFuel_eq_cleanExt f l0 (by omega)
      have hfr : cleanFuel f r0 = cleanExt (.core r0) := cleanFuel_eq_cleanExt f r0 (by omega)
      rw [hfl, hfr]
      cases hcl : cleanExt (.core l0) with
      | const ca => cases ca <;> rfl
      | core l' =>
        cases hcr : cleanExt (.core r0) with
        | const cb => cases cb <;> rfl
        | core r' =>
          have hl' : l'.leafCount ≤ l0.leafCount := by
            have hs := (cleanExt_spec (.core l0)).1.2.1; rw [hcl] at hs; exact hs
          have hr' : r'.leafCount ≤ r0.leafCount := by
            have hs := (cleanExt_spec (.core r0)).1.2.1; rw [hcr] at hs; exact hs
          simp only [fixOr, fixOrCore]
          cases leafSat? l' with
          | some p =>
            obtain ⟨a, v⟩ := p
            dsimp only
            by_cases hocc : occurs a r' = true
            · simp only [hocc, ite_true, extApply_clCore]
              congr 1
              cases hres : restrict1 a (!v) r' with
              | const _ => rfl
              | core r'' =>
                have hr'' : r''.leafCount ≤ r'.leafCount := by
                  have hle := restrict1_leafCount_le a (!v) r'; rw [hres] at hle; exact hle
                exact (cleanFuel_eq_cleanExt f r'' (by omega)).symm
            · have hocc' : occurs a r' = false := by cases ho : occurs a r' <;> simp_all
              simp [hocc']
          | none =>
            dsimp only
            cases leafSat? r' with
            | some p =>
              obtain ⟨a, v⟩ := p
              dsimp only
              by_cases hocc : occurs a l' = true
              · simp only [hocc, ite_true, extApply_clCore]
                congr 1
                cases hres : restrict1 a (!v) l' with
                | const _ => rfl
                | core l'' =>
                  have hl'' : l''.leafCount ≤ l'.leafCount := by
                    have hle := restrict1_leafCount_le a (!v) l'; rw [hres] at hle; exact hle
                  exact (cleanFuel_eq_cleanExt f l'' (by omega)).symm
              · have hocc' : occurs a l' = false := by cases ho : occurs a l' <;> simp_all
                simp [hocc']
            | none => rfl

theorem cleanRestrict1_and {n : Nat} (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    cleanRestrict1 i b (.core (.and l r)) =
      fixAnd (clCore (n := n)) (cleanRestrict1 i b (.core l)) (cleanRestrict1 i b (.core r)) := by
  unfold cleanRestrict1 restrictExt
  dsimp only
  rw [restrict1_and, fixAnd_clCore_eq_cleanExt]

theorem cleanRestrict1_or {n : Nat} (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    cleanRestrict1 i b (.core (.or l r)) =
      fixOr (clCore (n := n)) (cleanRestrict1 i b (.core l)) (cleanRestrict1 i b (.core r)) := by
  unfold cleanRestrict1 restrictExt
  dsimp only
  rw [restrict1_or, fixOr_clCore_eq_cleanExt]

end Cslib.Circuits.Boolean.PatersonZwick
