/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.Potential
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Symmetric `≤ 1`-leaf slack and pointwise binary-gate composition bounds

Defines the one-step potential sum `muSum1`, symmetric `≤ 1`-leaf slack `kLe1`, and De Morgan
duality (`nnfDual`, `extDual`) for the clean-room rational two-weight twig potential
`μ = 7 * L + 2 * tw` (`Γ = 25 / 16`, after [Paterson and Zwick, Sections 2–3][PatersonZwick1993]),
and proves pointwise `fixAnd`/`fixOr` potential-plus-slack composition inequalities together with
the literal-child attachment steps (`one_leaf_step_L`, `one_leaf_step_R`).

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.muSum1`: sum of `μ` over all single-variable clean
  restrictions in `V × Bool`.
* `Cslib.Circuits.Boolean.PatersonZwick.isLe1`, `Cslib.Circuits.Boolean.PatersonZwick.kLe1`:
  indicator and count of single-variable restrictions collapsing to at most one leaf.
* `Cslib.Circuits.Boolean.PatersonZwick.nnfDual`,
  `Cslib.Circuits.Boolean.PatersonZwick.extDual`: De Morgan duality involutions on `NnfFormula`
  and `ExtFormula`, preserving leaf count, potential `μ`, cleanliness, and commuting with
  `cleanRestrict1` while exchanging `fixAnd` and `fixOr`.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.fixAnd_theta_base`,
  `Cslib.Circuits.Boolean.PatersonZwick.fixOr_theta_base`: pointwise potential-plus-slack
  composition bounds at binary gates.
* `Cslib.Circuits.Boolean.PatersonZwick.one_leaf_step_L`,
  `Cslib.Circuits.Boolean.PatersonZwick.one_leaf_step_R`: inductive step when one child is a
  literal leaf and its sibling has at least two leaves.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

/-- Sum of `μ_ext(cleanRestrict1 i b E)` over `(i, b) ∈ V × Bool`. -/
@[expose] def muSum1 {n : Nat} (V : List (Fin n)) (E : ExtFormula n) : Nat :=
  (V.map fun i => muExt (cleanRestrict1 i false E) + muExt (cleanRestrict1 i true E)).sum

/-- Indicator `1` iff `E.leafCount ≤ 1` (collapsed to `.const` or single literal). -/
def isLe1 {n : Nat} (E : ExtFormula n) : Nat :=
  if E.leafCount ≤ 1 then 1 else 0

/-- Count of restrictions `(i, b) ∈ V × Bool` with `L(cleanRestrict1 i b E) ≤ 1`. -/
@[expose] def kLe1 {n : Nat} (V : List (Fin n)) (E : ExtFormula n) : Nat :=
  (V.map fun i => isLe1 (cleanRestrict1 i false E) + isLe1 (cleanRestrict1 i true E)).sum

theorem isLe1_const {n : Nat} (b : Bool) : isLe1 (.const b : ExtFormula n) = 1 := by rfl

theorem isLe1_of_leaf {n : Nat} {F : NnfFormula n} (h : isLeaf F = true) :
    isLe1 (.core F) = 1 := by
  have hL : F.leafCount = 1 := (leafCount_eq_one_iff_isLeaf F).mpr h
  simp [isLe1, ExtFormula.leafCount, hL]

theorem isLe1_of_two_le {n : Nat} {F : NnfFormula n} (h : 2 ≤ F.leafCount) :
    isLe1 (.core F) = 0 := by
  unfold isLe1
  by_cases h1 : (ExtFormula.core F).leafCount ≤ 1
  · simp [ExtFormula.leafCount] at h1; omega
  · rw [ite_eq_right h1]

theorem isLe1_le_one {n : Nat} (E : ExtFormula n) : isLe1 E ≤ 1 := by
  unfold isLe1; split <;> omega

theorem muExt_core_add_of_two_le {n : Nat} {l r : NnfFormula n}
    (hl : 2 ≤ l.leafCount) (hr : 2 ≤ r.leafCount) :
    mu (.and l r) = mu l + mu r ∧ mu (.or l r) = mu l + mu r := by
  have hlf : isLeaf l = false := (two_le_leafCount_iff_not_isLeaf l).mp hl
  have hrf : isLeaf r = false := (two_le_leafCount_iff_not_isLeaf r).mp hr
  simp only [mu, tw, NnfFormula.leafCount, hlf, hrf, Bool.and_self, Bool.false_eq_true, ite_false]
  omega

private theorem muExt_core_add_litL {n : Nat} {l r : NnfFormula n}
    (hl : isLeaf l = true) (hr : 2 ≤ r.leafCount) :
    mu (.and l r) = 7 + mu r ∧ mu (.or l r) = 7 + mu r := by
  have hLl := (leafCount_eq_one_iff_isLeaf l).mpr hl
  have htwl : tw l = 0 := tw_eq_zero_of_isLeaf hl
  have hrf : isLeaf r = false := (two_le_leafCount_iff_not_isLeaf r).mp hr
  simp only [mu, tw, NnfFormula.leafCount, hl, hrf, Bool.true_and, Bool.false_eq_true, ite_false,
    hLl, htwl]
  omega

private theorem muExt_core_add_litR {n : Nat} {l r : NnfFormula n}
    (hl : 2 ≤ l.leafCount) (hr : isLeaf r = true) :
    mu (.and l r) = mu l + 7 ∧ mu (.or l r) = mu l + 7 := by
  have hLr := (leafCount_eq_one_iff_isLeaf r).mpr hr
  have htwr : tw r = 0 := tw_eq_zero_of_isLeaf hr
  have hlf : isLeaf l = false := (two_le_leafCount_iff_not_isLeaf l).mp hl
  simp only [mu, tw, NnfFormula.leafCount, hlf, hr, Bool.false_and, Bool.false_eq_true, ite_false,
    hLr, htwr]
  omega

theorem cleanRestrict1_of_not_occurs {n : Nat} (i : Fin n) (b : Bool) (G : NnfFormula n)
    (hc : IsClean G) (hocc : occurs i G = false) :
    cleanRestrict1 i b (.core G) = .core G := by
  unfold cleanRestrict1 restrictExt
  dsimp only
  rw [restrict1_of_not_occurs i b G hocc]
  exact cleanExt_of_isClean G hc

/-! ### De Morgan duality involution -/

/-- De Morgan dual of an NNF formula: swaps `.var ↔ .nvar` and `.and ↔ .or`. -/
@[expose] def nnfDual {n : Nat} : NnfFormula n → NnfFormula n
  | .var i => .nvar i
  | .nvar i => .var i
  | .and l r => .or (nnfDual l) (nnfDual r)
  | .or l r => .and (nnfDual l) (nnfDual r)

/-- De Morgan dual of an extended formula: negates constants and dualizes cores. -/
@[expose] def extDual {n : Nat} : ExtFormula n → ExtFormula n
  | .const b => .const (!b)
  | .core F => .core (nnfDual F)

theorem nnfDual_involutive {n : Nat} (F : NnfFormula n) : nnfDual (nnfDual F) = F := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [nnfDual, ihl, ihr]

theorem extDual_involutive {n : Nat} (E : ExtFormula n) : extDual (extDual E) = E := by
  cases E <;> simp [extDual, nnfDual_involutive]

theorem leafCount_nnfDual {n : Nat} (F : NnfFormula n) : (nnfDual F).leafCount = F.leafCount := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [nnfDual, NnfFormula.leafCount, ihl, ihr]

theorem leafCount_extDual {n : Nat} (E : ExtFormula n) : (extDual E).leafCount = E.leafCount := by
  cases E <;> simp [extDual, ExtFormula.leafCount, leafCount_nnfDual]

theorem isLeaf_nnfDual {n : Nat} (F : NnfFormula n) : isLeaf (nnfDual F) = isLeaf F := by
  cases F <;> rfl

theorem tw_nnfDual {n : Nat} (F : NnfFormula n) : tw (nnfDual F) = tw F := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [nnfDual, tw, isLeaf_nnfDual, ihl, ihr]

theorem mu_nnfDual {n : Nat} (F : NnfFormula n) : mu (nnfDual F) = mu F := by
  simp [mu, leafCount_nnfDual, tw_nnfDual]

theorem muExt_extDual {n : Nat} (E : ExtFormula n) : muExt (extDual E) = muExt E := by
  cases E <;> simp [extDual, muExt, mu_nnfDual]

theorem isLe1_extDual {n : Nat} (E : ExtFormula n) : isLe1 (extDual E) = isLe1 E := by
  simp [isLe1, leafCount_extDual]

theorem occurs_nnfDual {n : Nat} (i : Fin n) (F : NnfFormula n) :
    occurs i (nnfDual F) = occurs i F := by
  induction F with
  | var _ | nvar _ => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp [nnfDual, occurs, ihl, ihr]

theorem leafVar?_nnfDual {n : Nat} (F : NnfFormula n) : leafVar? (nnfDual F) = leafVar? F := by
  cases F <;> rfl

theorem leafSat?_nnfDual {n : Nat} (F : NnfFormula n) :
    leafSat? (nnfDual F) = (leafSat? F).map fun p => (p.1, !p.2) := by
  cases F <;> rfl

theorem isClean_nnfDual {n : Nat} (F : NnfFormula n) : IsClean (nnfDual F) ↔ IsClean F := by
  induction F with
  | var _ | nvar _ => simp [nnfDual, IsClean]
  | and l r ihl ihr | or l r ihl ihr =>
    simp [nnfDual, IsClean, SibOK, ihl, ihr, leafVar?_nnfDual, occurs_nnfDual]

private theorem mkOr_extDual {n : Nat} (El Er : ExtFormula n) :
    mkOr (extDual El) (extDual Er) = extDual (mkAnd El Er) := by
  cases El with
  | const ca => cases ca <;> cases Er <;> rfl
  | core l =>
    cases Er with
    | const cb => cases cb <;> rfl
    | core r => rfl

private theorem mkAnd_extDual {n : Nat} (El Er : ExtFormula n) :
    mkAnd (extDual El) (extDual Er) = extDual (mkOr El Er) := by
  rw [← extDual_involutive (mkAnd ..), ← mkOr_extDual, extDual_involutive, extDual_involutive]

private theorem restrict1_nnfDual {n : Nat} (i : Fin n) (b : Bool) (F : NnfFormula n) :
    restrict1 i b (nnfDual F) = extDual (restrict1 i b F) := by
  induction F with
  | var j =>
    by_cases h : j = i
    · subst h; simp [nnfDual, restrict1_var_self, restrict1_nvar_self, extDual]
    · have h1 : occurs i (.var j) = false := by simp [occurs, h]
      have h2 : occurs i (.nvar j) = false := by simp [occurs, h]
      simp [nnfDual, restrict1_of_not_occurs _ _ _ h1, restrict1_of_not_occurs _ _ _ h2, extDual]
  | nvar j =>
    by_cases h : j = i
    · subst h; simp [nnfDual, restrict1_var_self, restrict1_nvar_self, extDual]
    · have h1 : occurs i (.nvar j) = false := by simp [occurs, h]
      have h2 : occurs i (.var j) = false := by simp [occurs, h]
      simp [nnfDual, restrict1_of_not_occurs _ _ _ h1, restrict1_of_not_occurs _ _ _ h2, extDual]
  | and l r ihl ihr =>
    simp [nnfDual, restrict1_and, restrict1_or, mkOr_extDual, ihl, ihr]
  | or l r ihl ihr =>
    simp [nnfDual, restrict1_and, restrict1_or, mkAnd_extDual, ihl, ihr]

private theorem extApply_extDual {n : Nat} {cl : NnfFormula n → ExtFormula n}
    (hcl : ∀ G, cl (nnfDual G) = extDual (cl G)) (E : ExtFormula n) :
    extApply cl (extDual E) = extDual (extApply cl E) := by
  cases E with
  | const _ => rfl
  | core G => exact hcl G

private theorem fixOr_extDual {n : Nat} {cl : NnfFormula n → ExtFormula n}
    (hext : ∀ E, extApply cl (extDual E) = extDual (extApply cl E)) (El Er : ExtFormula n) :
    fixOr cl (extDual El) (extDual Er) = extDual (fixAnd cl El Er) := by
  cases El with
  | const ca =>
    cases ca <;> cases Er <;> rfl
  | core l =>
    cases Er with
    | const cb => cases cb <;> rfl
    | core r =>
      simp only [extDual, fixOr, fixAnd, fixOrCore, fixAndCore, leafSat?_nnfDual, occurs_nnfDual]
      cases leafSat? l with
      | some p =>
        simp only [Option.map_some, Bool.not_not]
        split
        · rw [restrict1_nnfDual, hext]; exact mkOr_extDual (.core l) _
        · rfl
      | none =>
        simp only [Option.map_none]
        cases leafSat? r with
        | some p =>
          simp only [Option.map_some, Bool.not_not]
          split
          · rw [restrict1_nnfDual, hext]; exact mkOr_extDual _ (.core r)
          · rfl
        | none => rfl

private theorem fixAnd_extDual {n : Nat} {cl : NnfFormula n → ExtFormula n}
    (hext : ∀ E, extApply cl (extDual E) = extDual (extApply cl E)) (El Er : ExtFormula n) :
    fixAnd cl (extDual El) (extDual Er) = extDual (fixOr cl El Er) := by
  rw [← extDual_involutive (fixAnd cl ..), ← fixOr_extDual hext,
    extDual_involutive, extDual_involutive]

private theorem cleanFuel_nnfDual {n : Nat} (f : Nat) (F : NnfFormula n) :
    cleanFuel f (nnfDual F) = extDual (cleanFuel f F) := by
  induction f generalizing F with
  | zero => rfl
  | succ f ih =>
    cases F with
    | var _ | nvar _ => rfl
    | and l r =>
      simp only [nnfDual, cleanFuel, ih]
      exact fixOr_extDual (extApply_extDual ih) _ _
    | or l r =>
      simp only [nnfDual, cleanFuel, ih]
      exact fixAnd_extDual (extApply_extDual ih) _ _

theorem cleanExt_extDual {n : Nat} (E : ExtFormula n) :
    cleanExt (extDual E) = extDual (cleanExt E) := by
  cases E with
  | const _ => rfl
  | core G => simp [extDual, cleanExt, leafCount_nnfDual, cleanFuel_nnfDual]

theorem fixOr_clCore_extDual {n : Nat} (El Er : ExtFormula n) :
    fixOr (clCore (n := n)) (extDual El) (extDual Er) = extDual (fixAnd (clCore (n := n)) El Er) :=
  fixOr_extDual (fun E => by rw [extApply_clCore, extApply_clCore, cleanExt_extDual]) El Er

theorem cleanRestrict1_extDual {n : Nat} (i : Fin n) (b : Bool) (E : ExtFormula n) :
    cleanRestrict1 i b (extDual E) = extDual (cleanRestrict1 i b E) := by
  cases E with
  | const _ => rfl
  | core G =>
    unfold cleanRestrict1 restrictExt
    dsimp only [extDual]
    rw [restrict1_nnfDual, cleanExt_extDual]
    rfl

theorem muSum1_extDual {n : Nat} (V : List (Fin n)) (E : ExtFormula n) :
    muSum1 V (extDual E) = muSum1 V E := by
  simp only [muSum1, cleanRestrict1_extDual, muExt_extDual]

theorem kLe1_extDual {n : Nat} (V : List (Fin n)) (E : ExtFormula n) :
    kLe1 V (extDual E) = kLe1 V E := by
  simp only [kLe1, cleanRestrict1_extDual, isLe1_extDual]

private theorem isLe1_core_nnfDual {n : Nat} (F : NnfFormula n) :
    isLe1 (.core (nnfDual F)) = isLe1 (.core F) := isLe1_extDual (.core F)

private theorem muSum1_core_nnfDual {n : Nat} (V : List (Fin n)) (F : NnfFormula n) :
    muSum1 V (.core (nnfDual F)) = muSum1 V (.core F) := muSum1_extDual V (.core F)

private theorem kLe1_core_nnfDual {n : Nat} (V : List (Fin n)) (F : NnfFormula n) :
    kLe1 V (.core (nnfDual F)) = kLe1 V (.core F) := kLe1_extDual V (.core F)

/-! ### Pointwise binary-gate composition bounds -/

private theorem muExt_cleanExt_restrict1_lt {n : Nat} (a : Fin n) (v : Bool) (G : NnfFormula n)
    (hocc : occurs a G = true) :
    muExt (cleanExt (restrict1 a v G)) + 7 ≤ mu G := by
  have hlt := restrict1_leafCount_lt_of_occurs a v G hocc
  have hL : (cleanExt (restrict1 a v G)).leafCount + 1 ≤ G.leafCount := by
    have h1 := (cleanExt_spec (restrict1 a v G)).1.2.1
    omega
  have htw : twExt (cleanExt (restrict1 a v G)) ≤ tw G :=
    Nat.le_trans (twExt_cleanExt_le (restrict1 a v G)) (twExt_restrict1_le a v G)
  rw [muExt_eq_seven_add_two_tw]
  unfold mu
  omega

/-- Shared case analysis when a literal leaf `lit` restricts variable `a` inside an occurring
sibling `sib` under `mkAnd` (either left-child or right-child orientation). -/
private theorem mkAnd_lit_cleanRestrict_theta {n : Nat} (isLeft : Bool)
    (lit sib : NnfFormula n) (a : Fin n) (v : Bool)
    (hlit : isLeaf lit = true) (hocc : occurs a sib = true) :
    let E' := cleanExt (restrict1 a v sib)
    let Ef := if isLeft then mkAnd (.core lit) E' else mkAnd E' (.core lit)
    (2 ≤ sib.leafCount →
      8 * muExt Ef + 16 * isLe1 Ef + 72 ≤
        8 * (mu lit + mu sib) + 16 * isLe1 (.core lit) + 16 * isLe1 (.core sib)) ∧
    (8 * muExt Ef + 16 * isLe1 Ef + 16 ≤
      8 * (mu lit + mu sib) + 16 * isLe1 (.core lit) + 16 * isLe1 (.core sib)) := by
  intro E' Ef
  have hmulit : mu lit = 7 := mu_leaf hlit
  have hle1lit : isLe1 (.core lit) = 1 := isLe1_of_leaf hlit
  have hred := muExt_cleanExt_restrict1_lt a v sib hocc
  have hmu_ge7 : 7 ≤ mu sib := by have := nnfFormula_leafCount_pos sib; unfold mu; omega
  cases hE : cleanExt (restrict1 a v sib) with
  | const cb =>
    have hconst : 8 * muExt Ef + 16 * isLe1 Ef ≤ 72 := by
      cases isLeft <;> cases cb <;>
        simp [Ef, E', hE, mkAnd, muExt, isLe1_const, hmulit, hle1lit]
    exact ⟨fun hs2 => by have := mu_ge_16_of_two_le hs2; omega, by omega⟩
  | core s'' =>
    rw [hE] at hred
    simp only [muExt] at hred
    have hEf_core : Ef = .core (if isLeft then .and lit s'' else .and s'' lit) := by
      cases isLeft <;> simp [Ef, E', hE, mkAnd]
    have hle1g : isLe1 Ef = 0 := by
      rw [hEf_core]; apply isLe1_of_two_le
      have := nnfFormula_leafCount_pos lit; have := nnfFormula_leafCount_pos s''
      cases isLeft <;> simp [NnfFormula.leafCount] <;> omega
    by_cases hs''leaf : isLeaf s'' = true
    · have hmu_Ef : muExt Ef = 16 := by
        rw [hEf_core]; simp only [muExt]
        cases isLeft
        · exact (mu_twig hs''leaf hlit).1
        · exact (mu_twig hlit hs''leaf).1
      have hs2_of_core : 2 ≤ sib.leafCount := by
        have := (cleanExt_spec (restrict1 a v sib)).1.2.1
        have := restrict1_leafCount_lt_of_occurs a v sib hocc
        have := (leafCount_eq_one_iff_isLeaf s'').mpr hs''leaf
        rw [hE] at *; simp [ExtFormula.leafCount] at *; omega
      have h16 := mu_ge_16_of_two_le hs2_of_core
      rw [hmu_Ef, hle1g, hmulit, hle1lit, isLe1_of_two_le hs2_of_core]
      exact ⟨fun _ => by omega, by omega⟩
    · have hs''f : isLeaf s'' = false := by cases h : isLeaf s'' <;> simp_all
      have hs''2 : 2 ≤ s''.leafCount := (two_le_leafCount_iff_not_isLeaf s'').mpr hs''f
      have hmu_Ef : muExt Ef = 7 + mu s'' := by
        rw [hEf_core]; simp only [muExt]
        cases isLeft
        · have := (muExt_core_add_litR hs''2 hlit).1
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · exact (muExt_core_add_litL hlit hs''2).1
      rw [hmu_Ef, hle1g, hmulit, hle1lit]
      exact ⟨fun hs2 => by rw [isLe1_of_two_le hs2]; omega, by omega⟩

/-- Key single-gate `theta` bound for `fixAnd`:
    `8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er`,
    plus automatic `+16` surplus whenever either child has `L ≤ 1`. -/
theorem fixAnd_theta_base {n : Nat} (El Er : ExtFormula n) :
    let Ef := fixAnd (clCore (n := n)) El Er
    8 * muExt Ef + 16 * isLe1 Ef +
      (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er := by
  intro Ef
  cases El with
  | const ca =>
    cases ca with
    | false =>
      have hEf : Ef = .const false := rfl
      rw [hEf]
      simp only [isLe1_const, true_or, ite_true]
      cases Er with
      | const _ => simp [muExt, isLe1_const]
      | core F =>
        have := nnfFormula_leafCount_pos F
        have : 7 ≤ mu F := by unfold mu; omega
        simp [muExt]; omega
    | true =>
      have hEf : Ef = Er := by simp [Ef, fixAnd, mkAnd]
      rw [hEf]
      simp only [isLe1_const, true_or, ite_true]
      omega
  | core l =>
    cases Er with
    | const cb =>
      cases cb with
      | false =>
        have hEf : Ef = .const false := by simp [Ef, fixAnd, mkAnd]
        rw [hEf]
        by_cases hl : isLeaf l = true
        · simp [muExt, isLe1_const, isLe1_of_leaf hl, mu_leaf hl]
        · have hlf : isLeaf l = false := by cases h : isLeaf l <;> simp_all
          have := mu_ge_16_of_two_le ((two_le_leafCount_iff_not_isLeaf l).mpr hlf)
          simp [muExt, isLe1_const]; omega
      | true =>
        have hEf : Ef = .core l := by simp [Ef, fixAnd, mkAnd]
        rw [hEf]
        simp [muExt, isLe1_const]
    | core r =>
      dsimp only [Ef, fixAnd, fixAndCore]
      cases hsl : leafSat? l with
      | some p =>
        obtain ⟨a, v⟩ := p
        have hlleaf : isLeaf l = true := by
          rw [isLeaf_iff_leafVar?, leafVar?_of_leafSat? hsl]; rfl
        have hmul : mu l = 7 := mu_leaf hlleaf
        have hle1l : isLe1 (.core l) = 1 := isLe1_of_leaf hlleaf
        dsimp only
        cases hocc : occurs a r with
        | true =>
          simp only [ite_true, extApply_clCore, hle1l, true_or, muExt]
          have h := (mkAnd_lit_cleanRestrict_theta true l r a v hlleaf hocc).2
          simp only [↓reduceIte, hle1l] at h
          exact h
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hle1g : isLe1 (.core (.and l r)) = 0 := by
            apply isLe1_of_two_le
            have := nnfFormula_leafCount_pos l; have := nnfFormula_leafCount_pos r
            simp [NnfFormula.leafCount]; omega
          by_cases hrleaf : isLeaf r = true
          · have htwg := mu_twig hlleaf hrleaf
            simp only [muExt, htwg.1, hle1g, hmul, mu_leaf hrleaf, hle1l, isLe1_of_leaf hrleaf,
              true_or, ite_true]
            omega
          · have hrf : isLeaf r = false := by cases hr : isLeaf r <;> simp_all
            have hr2 : 2 ≤ r.leafCount := (two_le_leafCount_iff_not_isLeaf r).mpr hrf
            have hadd := muExt_core_add_litL hlleaf hr2
            simp only [muExt, hadd.1, hle1g, hmul, hle1l, isLe1_of_two_le hr2, true_or, ite_true]
            omega
      | none =>
        have hlf : isLeaf l = false := by
          have h := leafVar?_eq_none_of_leafSat? hsl
          rw [isLeaf_iff_leafVar?, h]; rfl
        have hl2 : 2 ≤ l.leafCount := (two_le_leafCount_iff_not_isLeaf l).mpr hlf
        have hle1l : isLe1 (.core l) = 0 := isLe1_of_two_le hl2
        dsimp only
        cases hsr : leafSat? r with
        | some p =>
          obtain ⟨a, v⟩ := p
          have hrleaf : isLeaf r = true := by
            rw [isLeaf_iff_leafVar?, leafVar?_of_leafSat? hsr]; rfl
          have hmur : mu r = 7 := mu_leaf hrleaf
          have hle1r : isLe1 (.core r) = 1 := isLe1_of_leaf hrleaf
          dsimp only
          cases hocc : occurs a l with
          | true =>
            simp only [ite_true, extApply_clCore, hle1r, or_true]
            have h := (mkAnd_lit_cleanRestrict_theta false r l a v hrleaf hocc).2
            simp only [Bool.false_eq_true, ↓reduceIte, hle1r] at h
            change 8 * muExt _ + 16 * isLe1 _ + 16 ≤
              8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * 1
            omega
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hle1g : isLe1 (.core (.and l r)) = 0 := by
              apply isLe1_of_two_le
              have := nnfFormula_leafCount_pos l; have := nnfFormula_leafCount_pos r
              simp [NnfFormula.leafCount]; omega
            have hadd := muExt_core_add_litR hl2 hrleaf
            simp only [muExt, hadd.1, hle1g, hmur, hle1l, hle1r, or_true, ite_true]
            omega
        | none =>
          have hrf : isLeaf r = false := by
            have h := leafVar?_eq_none_of_leafSat? hsr
            rw [isLeaf_iff_leafVar?, h]; rfl
          have hr2 : 2 ≤ r.leafCount := (two_le_leafCount_iff_not_isLeaf r).mpr hrf
          have hle1r : isLe1 (.core r) = 0 := isLe1_of_two_le hr2
          have hle1g : isLe1 (.core (.and l r)) = 0 := by
            apply isLe1_of_two_le; simp [NnfFormula.leafCount]; omega
          have hadd := muExt_core_add_of_two_le hl2 hr2
          simp only [muExt, hadd.1, hle1g, hle1l, hle1r]
          rw [ite_eq_right (by omega)]

theorem fixOr_theta_base {n : Nat} (El Er : ExtFormula n) :
    let Ef := fixOr (clCore (n := n)) El Er
    8 * muExt Ef + 16 * isLe1 Ef +
      (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er := by
  have h := fixAnd_theta_base (extDual El) (extDual Er)
  dsimp only at h ⊢
  rw [← extDual_involutive El, ← extDual_involutive Er, fixOr_clCore_extDual,
    muExt_extDual, isLe1_extDual]
  simpa only [muExt_extDual, isLe1_extDual] using h

private theorem theta_le_R_of_base {n : Nat} {Ef El Er : ExtFormula n}
    (h : 8 * muExt Ef + 16 * isLe1 Ef +
        (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
        8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er) :
    8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 Er := by
  by_cases h1 : isLe1 El = 1
  · rw [ite_eq_left (Or.inl h1), h1] at h; omega
  · have h0 : isLe1 El = 0 := by have := isLe1_le_one El; omega
    rw [h0] at h; omega

private theorem theta_le_L_of_base {n : Nat} {Ef El Er : ExtFormula n}
    (h : 8 * muExt Ef + 16 * isLe1 Ef +
        (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
        8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er) :
    8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 El := by
  by_cases h1 : isLe1 Er = 1
  · rw [ite_eq_left (Or.inr h1), h1] at h; omega
  · have h0 : isLe1 Er = 0 := by have := isLe1_le_one Er; omega
    rw [h0] at h; omega

theorem fixAnd_theta_le_R {n : Nat} (El Er : ExtFormula n) :
    let Ef := fixAnd (clCore (n := n)) El Er
    8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 Er :=
  theta_le_R_of_base (fixAnd_theta_base El Er)

theorem fixAnd_theta_le_L {n : Nat} (El Er : ExtFormula n) :
    let Ef := fixAnd (clCore (n := n)) El Er
    8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 El :=
  theta_le_L_of_base (fixAnd_theta_base El Er)

theorem fixOr_theta_le_R {n : Nat} (El Er : ExtFormula n) :
    let Ef := fixOr (clCore (n := n)) El Er
    8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 Er :=
  theta_le_R_of_base (fixOr_theta_base El Er)

theorem fixOr_theta_le_L {n : Nat} (El Er : ExtFormula n) :
    let Ef := fixOr (clCore (n := n)) El Er
    8 * muExt Ef + 16 * isLe1 Ef ≤ 8 * (muExt El + muExt Er) + 16 * isLe1 El :=
  theta_le_L_of_base (fixOr_theta_base El Er)

theorem fixAnd_theta_litL_occurs {n : Nat} (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : 2 ≤ r.leafCount) (hocc : occurs a r = true) :
    let Ef := fixAnd (clCore (n := n)) (.core l) (.core r)
    8 * muExt Ef + 16 * isLe1 Ef + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have hlleaf : isLeaf l = true := by rw [isLeaf_iff_leafVar?, hl]; rfl
  obtain ⟨v, hsl⟩ : ∃ v, leafSat? l = some (a, v) := by
    rcases leafVar?_some hl with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  dsimp only [fixAnd, fixAndCore]
  rw [hsl]
  dsimp only
  rw [ite_eq_left hocc, extApply_clCore]
  exact (mkAnd_lit_cleanRestrict_theta true l r a v hlleaf hocc).1 hr

theorem fixOr_theta_litL_occurs {n : Nat} (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : 2 ≤ r.leafCount) (hocc : occurs a r = true) :
    let Ef := fixOr (clCore (n := n)) (.core l) (.core r)
    8 * muExt Ef + 16 * isLe1 Ef + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have h := fixAnd_theta_litL_occurs (nnfDual l) (nnfDual r) a
    (by rwa [leafVar?_nnfDual]) (by rwa [leafCount_nnfDual]) (by rwa [occurs_nnfDual])
  dsimp only at h ⊢
  rw [← nnfDual_involutive l, ← nnfDual_involutive r]
  change 8 * muExt (fixOr (clCore (n := n)) (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) +
      16 * isLe1 (fixOr (clCore (n := n)) (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) + 72 ≤ _
  rw [fixOr_clCore_extDual, muExt_extDual, isLe1_extDual]
  simpa only [mu_nnfDual, isLe1_core_nnfDual] using h

theorem fixAnd_theta_litR_occurs {n : Nat} (l r : NnfFormula n) (a : Fin n)
    (hl : 2 ≤ l.leafCount) (hr : leafVar? r = some a) (hocc : occurs a l = true) :
    let Ef := fixAnd (clCore (n := n)) (.core l) (.core r)
    8 * muExt Ef + 16 * isLe1 Ef + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have hlnone : leafSat? l = none := by
    have hlf : isLeaf l = false := (two_le_leafCount_iff_not_isLeaf l).mp hl
    cases l <;> simp [isLeaf] at hlf <;> rfl
  have hrleaf : isLeaf r = true := by rw [isLeaf_iff_leafVar?, hr]; rfl
  obtain ⟨v, hsr⟩ : ∃ v, leafSat? r = some (a, v) := by
    rcases leafVar?_some hr with rfl | rfl <;> first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
  dsimp only [fixAnd, fixAndCore]
  rw [hlnone]
  dsimp only
  rw [hsr]
  dsimp only
  rw [ite_eq_left hocc, extApply_clCore]
  have h := (mkAnd_lit_cleanRestrict_theta false r l a v hrleaf hocc).1 hl
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  omega

theorem fixOr_theta_litR_occurs {n : Nat} (l r : NnfFormula n) (a : Fin n)
    (hl : 2 ≤ l.leafCount) (hr : leafVar? r = some a) (hocc : occurs a l = true) :
    let Ef := fixOr (clCore (n := n)) (.core l) (.core r)
    8 * muExt Ef + 16 * isLe1 Ef + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have h := fixAnd_theta_litR_occurs (nnfDual l) (nnfDual r) a
    (by rwa [leafCount_nnfDual]) (by rwa [leafVar?_nnfDual]) (by rwa [occurs_nnfDual])
  dsimp only at h ⊢
  rw [← nnfDual_involutive l, ← nnfDual_involutive r]
  change 8 * muExt (fixOr (clCore (n := n)) (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) +
      16 * isLe1 (fixOr (clCore (n := n)) (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) + 72 ≤ _
  rw [fixOr_clCore_extDual, muExt_extDual, isLe1_extDual]
  simpa only [mu_nnfDual, isLe1_core_nnfDual] using h

theorem fixAnd_theta_same_litVar {n : Nat} (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : leafVar? r = some a) :
    let Ef := fixAnd (clCore (n := n)) (.core l) (.core r)
    8 * muExt Ef + 16 * isLe1 Ef + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  intro Ef
  have hlleaf : isLeaf l = true := by rw [isLeaf_iff_leafVar?, hl]; rfl
  have hrleaf : isLeaf r = true := by rw [isLeaf_iff_leafVar?, hr]; rfl
  have hmul : mu l = 7 := mu_leaf hlleaf
  have hmur : mu r = 7 := mu_leaf hrleaf
  have hle1l : isLe1 (.core l) = 1 := isLe1_of_leaf hlleaf
  have hle1r : isLe1 (.core r) = 1 := isLe1_of_leaf hrleaf
  rcases leafVar?_some hl with rfl | rfl <;> rcases leafVar?_some hr with rfl | rfl <;>
    simp [Ef, fixAnd, fixAndCore, leafSat?, occurs, extApply_clCore, restrict1_var_self,
      restrict1_nvar_self, cleanExt, mkAnd, muExt, isLe1_const, hmul, hmur, hle1l, hle1r]

theorem fixOr_theta_same_litVar {n : Nat} (l r : NnfFormula n) (a : Fin n)
    (hl : leafVar? l = some a) (hr : leafVar? r = some a) :
    let Ef := fixOr (clCore (n := n)) (.core l) (.core r)
    8 * muExt Ef + 16 * isLe1 Ef + 72 ≤
      8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
  have h := fixAnd_theta_same_litVar (nnfDual l) (nnfDual r) a
    (by rwa [leafVar?_nnfDual]) (by rwa [leafVar?_nnfDual])
  dsimp only at h ⊢
  rw [← nnfDual_involutive l, ← nnfDual_involutive r]
  change 8 * muExt (fixOr (clCore (n := n)) (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) +
      16 * isLe1 (fixOr (clCore (n := n)) (extDual (.core (nnfDual l)))
        (extDual (.core (nnfDual r)))) + 72 ≤ _
  rw [fixOr_clCore_extDual, muExt_extDual, isLe1_extDual]
  simpa only [mu_nnfDual, isLe1_core_nnfDual] using h

/-! ### Literal-child attachment steps -/

/-- Shared conjunction literal-child attachment step for left (`isLeft = true`) and right
(`isLeft = false`) literal children. -/
private theorem one_leaf_step_and_aux {n : Nat} (V : List (Fin n)) (hnd : V.Nodup)
    (isLeft : Bool) (lit sib : NnfFormula n) (a : Fin n)
    (hlit : leafVar? lit = some a) (hsib2 : 2 ≤ sib.leafCount)
    (hcs : IsClean sib) (hsib : occurs a sib = false) (haV : a ∈ V) (neg_s : Nat)
    (hOms : 8 * muSum1 V (.core sib) + 25 * mu sib + 16 * kLe1 V (.core sib) ≤
      16 * V.length * mu sib + neg_s) :
    let F : NnfFormula n := if isLeft then .and lit sib else .and sib lit
    8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) + 8 * mu sib ≤
      16 * V.length * mu F + neg_s + 79 := by
  intro F
  have hlitleaf : isLeaf lit = true := by rw [isLeaf_iff_leafVar?, hlit]; rfl
  have hmulit : mu lit = 7 := mu_leaf hlitleaf
  have hmuF : mu F = 7 + mu sib := by
    cases isLeft
    · have := (muExt_core_add_litR hsib2 hlitleaf).1
      simp only [F, Bool.false_eq_true, ↓reduceIte]; omega
    · exact (muExt_core_add_litL hlitleaf hsib2).1
  have hle1s : isLe1 (.core sib) = 0 := isLe1_of_two_le hsib2
  have hsa : ∀ b : Bool, cleanRestrict1 a b (.core sib) = .core sib :=
    fun b => cleanRestrict1_of_not_occurs a b sib hcs hsib
  have hcollapse : ∃ b0 : Bool,
      cleanRestrict1 a b0 (.core F) = .const false ∧
      cleanRestrict1 a (!b0) (.core F) = .core sib := by
    rcases leafVar?_some hlit with rfl | rfl
    · refine ⟨false, ?_, ?_⟩ <;> cases isLeft <;>
        (simp only [F, Bool.false_eq_true, ↓reduceIte, Bool.not_false];
         rw [cleanRestrict1_and, hsa];
         simp [cleanRestrict1, restrictExt, restrict1_var_self, cleanExt, fixAnd, mkAnd])
    · refine ⟨true, ?_, ?_⟩ <;> cases isLeft <;>
        (simp only [F, Bool.false_eq_true, ↓reduceIte, Bool.not_true];
         rw [cleanRestrict1_and, hsa];
         simp [cleanRestrict1, restrictExt, restrict1_nvar_self, cleanExt, fixAnd, mkAnd])
  have hpt : ∀ i ∈ V,
      8 * (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
      16 * (isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F))) +
      (if i = a then 8 * mu sib + 96 else 0) ≤
      112 +
      8 * (muExt (cleanRestrict1 i false (.core sib)) + muExt (cleanRestrict1 i true (.core sib))) +
      16 * (isLe1 (cleanRestrict1 i false (.core sib)) +
        isLe1 (cleanRestrict1 i true (.core sib))) := by
    intro i _
    by_cases hia : i = a
    · subst hia
      rw [ite_eq_left rfl, hsa false, hsa true, hle1s]
      obtain ⟨b0, hb0, hb1⟩ := hcollapse
      cases b0 <;> simp only [Bool.not_false, Bool.not_true] at hb1 <;>
        rw [hb0, hb1, muExt, isLe1_const, hle1s] <;> simp only [muExt] <;> omega
    · rw [ite_eq_right hia, Nat.add_zero]
      have hne : occurs i lit = false := by
        rw [leafVar?_occurs hlit i]; simp only [decide_eq_false_iff_not]; exact fun h => hia h.symm
      have hl_eq : ∀ b, cleanRestrict1 i b (.core lit) = .core lit :=
        fun b => cleanRestrict1_of_not_occurs i b lit (isClean_of_leafVar? hlit) hne
      have hmul0 : muExt (.core lit) = 7 := hmulit
      cases isLeft
      · have h0 := fixAnd_theta_le_L (cleanRestrict1 i false (.core sib)) (.core lit)
        have h1 := fixAnd_theta_le_L (cleanRestrict1 i true (.core sib)) (.core lit)
        simp only [F, Bool.false_eq_true, ↓reduceIte, cleanRestrict1_and, hl_eq]
        rw [hmul0] at h0 h1; omega
      · have h0 := fixAnd_theta_le_R (.core lit) (cleanRestrict1 i false (.core sib))
        have h1 := fixAnd_theta_le_R (.core lit) (cleanRestrict1 i true (.core sib))
        simp only [F, ↓reduceIte, cleanRestrict1_and, hl_eq]
        rw [hmul0] at h0 h1; omega
  have hsum := List.sum_le_sum hpt
  have hsingle : (V.map fun i => if i = a then 8 * mu sib + 96 else 0).sum = 8 * mu sib + 96 := by
    simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', haV]
  have hLHS : (V.map fun i =>
        8 * (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
        16 * (isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F))) +
        (if i = a then 8 * mu sib + 96 else 0)).sum =
      8 * muSum1 V (.core F) + 16 * kLe1 V (.core F) + (8 * mu sib + 96) := by
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, hsingle]
    rfl
  have hRHS : (V.map fun i =>
        112 +
        8 * (muExt (cleanRestrict1 i false (.core sib)) +
          muExt (cleanRestrict1 i true (.core sib))) +
        16 * (isLe1 (cleanRestrict1 i false (.core sib)) +
          isLe1 (cleanRestrict1 i true (.core sib)))).sum =
      V.length * 112 + 8 * muSum1 V (.core sib) + 16 * kLe1 V (.core sib) := by
    rw [List.sum_map_add, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
      List.sum_map_mul_left, List.sum_map_mul_left]
    rfl
  have hdist : 16 * V.length * (7 + mu sib) = V.length * 112 + 16 * V.length * mu sib := by
    rw [Nat.mul_add]
    have e : 16 * V.length * 7 = V.length * 112 := by ac_rfl
    omega
  rw [hLHS, hRHS] at hsum
  rw [hmuF, hdist]
  omega

/-- **Left literal-child attachment step**: when `l` is a literal leaf on variable `a ∈ V` absent
from a clean sibling `r` with `2 ≤ r.leafCount`, attaching `l` shifts the one-step
potential-plus-slack budget by at most `79 - 8 * mu r` (stated without subtraction). -/
theorem one_leaf_step_L {n : Nat} (V : List (Fin n)) (hnd : V.Nodup)
    (l r : NnfFormula n) (a : Fin n) (hl : leafVar? l = some a) (hr : 2 ≤ r.leafCount)
    (hcr : IsClean r) (hsib : occurs a r = false) (haV : a ∈ V) (neg_r : Nat)
    (hOmr : 8 * muSum1 V (.core r) + 25 * mu r + 16 * kLe1 V (.core r) ≤
      16 * V.length * mu r + neg_r) :
    (8 * muSum1 V (.core (.and l r)) + 25 * mu (.and l r) + 16 * kLe1 V (.core (.and l r)) +
      8 * mu r ≤
      16 * V.length * mu (.and l r) + neg_r + 79) ∧
    (8 * muSum1 V (.core (.or l r)) + 25 * mu (.or l r) + 16 * kLe1 V (.core (.or l r)) + 8 * mu r ≤
      16 * V.length * mu (.or l r) + neg_r + 79) := by
  refine ⟨one_leaf_step_and_aux V hnd true l r a hl hr hcr hsib haV neg_r hOmr, ?_⟩
  have h := one_leaf_step_and_aux V hnd true (nnfDual l) (nnfDual r) a
    (by rwa [leafVar?_nnfDual]) (by rwa [leafCount_nnfDual]) ((isClean_nnfDual r).2 hcr)
    (by rwa [occurs_nnfDual]) haV neg_r
    (by simpa only [mu_nnfDual, muSum1_core_nnfDual, kLe1_core_nnfDual] using hOmr)
  have hdual : nnfDual (NnfFormula.or l r) = .and (nnfDual l) (nnfDual r) := rfl
  simpa only [↓reduceIte, ← hdual, mu_nnfDual, muSum1_core_nnfDual, kLe1_core_nnfDual] using h

/-- **Right literal-child attachment step**: symmetric counterpart of `one_leaf_step_L` when `r` is
a literal leaf on variable `a ∈ V` absent from a clean sibling `l` with `2 ≤ l.leafCount`. -/
theorem one_leaf_step_R {n : Nat} (V : List (Fin n)) (hnd : V.Nodup)
    (l r : NnfFormula n) (a : Fin n) (hl : 2 ≤ l.leafCount) (hr : leafVar? r = some a)
    (hcl : IsClean l) (hsib : occurs a l = false) (haV : a ∈ V) (neg_l : Nat)
    (hOml : 8 * muSum1 V (.core l) + 25 * mu l + 16 * kLe1 V (.core l) ≤
      16 * V.length * mu l + neg_l) :
    (8 * muSum1 V (.core (.and l r)) + 25 * mu (.and l r) + 16 * kLe1 V (.core (.and l r)) +
      8 * mu l ≤
      16 * V.length * mu (.and l r) + neg_l + 79) ∧
    (8 * muSum1 V (.core (.or l r)) + 25 * mu (.or l r) + 16 * kLe1 V (.core (.or l r)) + 8 * mu l ≤
      16 * V.length * mu (.or l r) + neg_l + 79) := by
  refine ⟨one_leaf_step_and_aux V hnd false r l a hr hl hcl hsib haV neg_l hOml, ?_⟩
  have h := one_leaf_step_and_aux V hnd false (nnfDual r) (nnfDual l) a
    (by rwa [leafVar?_nnfDual]) (by rwa [leafCount_nnfDual]) ((isClean_nnfDual l).2 hcl)
    (by rwa [occurs_nnfDual]) haV neg_l
    (by simpa only [mu_nnfDual, muSum1_core_nnfDual, kLe1_core_nnfDual] using hOml)
  have hdual : nnfDual (NnfFormula.or l r) = .and (nnfDual l) (nnfDual r) := rfl
  simpa only [Bool.false_eq_true, ↓reduceIte, ← hdual, mu_nnfDual, muSum1_core_nnfDual,
    kLe1_core_nnfDual] using h

end Cslib.Circuits.Boolean.PatersonZwick
