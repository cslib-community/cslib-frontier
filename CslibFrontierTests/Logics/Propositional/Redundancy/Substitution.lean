/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Redundancy.Basic
import CslibFrontier.Logics.Propositional.Redundancy.SetBlocked
import CslibFrontier.Logics.Propositional.Redundancy.Substitution

/-!
# Client Tests for `PR`/`DPR`/`DPR⁻` and `SR`/`DSR`/`DSR⁻` Redundancy Proof Systems

Plain-`import` client tests exercising `Subst`, `IsPR`, `IsSR`, `IsDPRMinusProof`,
`IsDSRMinusProof`, and the proof-size hierarchy through their public APIs:

* Concrete substitution semantics (constant mapping, literal swap/negation, and tautological
  clause satisfaction under substitution).
* Strict separation witness `IsPR Γ C ∧ ¬ IsRATClause C Γ` on `Fin 2`.
* Strict separation witness `IsSR Γ C ∧ ¬ IsPR Γ C` on `Fin 5` using a genuine literal-renaming
  substitution `τ`.
* Concrete `IsDPRMinusProof` (`Fin 2`) and `IsDSRMinusProof` (`Fin 5`) refutations using clause
  deletion, no-new-variable verification, and soundness.
* `V = Empty` boundary cases and `#print axioms` guards.
-/

set_option linter.privateModule false

namespace Cslib.Logic.PL.Tests.RedundancySubstitution

open Cslib.Logic.PL Cslib.Logic.PL.Redundancy Finset

/-! ### 1. Concrete substitution semantics (`Fin 3`) -/

private def substSwap3 : Subst (Fin 3)
  | 0 => some (.lit (1, true))
  | 1 => some (.lit (0, false))
  | 2 => some (.const false)

private def formula3 : ClauseSet (Fin 3) :=
  {{(0, true), (2, true)}, {(1, false), (2, false)}}

example :
    substSwap3.applyClause {(0, true), (2, true)} = {(1, true)} := by
  ext m
  rw [Subst.mem_applyClause]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨l, rfl | rfl, h⟩
    · rw [Subst.applyLit_of_some (val := .lit (1, true)) rfl] at h
      simpa using h.symm
    · rw [Subst.applyLit_of_some (val := .const false) rfl] at h
      cases h
  · rintro rfl
    exact ⟨(0, true), Or.inl rfl, Subst.applyLit_of_some rfl⟩

/-- Tautological satisfaction under substitution: `x₀ ↦ x₁` satisfies `{+x₀, -x₁}` because the
substituted clause `{+x₁, -x₁}` is a tautology even though no literal maps to `.const true`. -/
example :
    Subst.SatisfiesClause
      (fun v : Fin 2 => if v = 0 then some (SubstVal.lit (1, true)) else none)
      {(0, true), (1, false)} := by
  rw [Subst.satisfiesClause_iff]
  right
  refine isTautology_iff.mpr ⟨(1, true), Subst.mem_applyClause.mpr ⟨(0, true), by simp, ?_⟩,
    Subst.mem_applyClause.mpr ⟨(1, false), by simp, ?_⟩⟩
  · exact Subst.applyLit_of_some (val := .lit (1, true)) (by simp)
  · exact Subst.applyLit_of_none (by simp)

example :
    let σ : Fin 3 → Bool := fun i => i == 1
    (substSwap3.applyFormula formula3).Sat σ ↔ formula3.Sat (substSwap3.evalAssign σ) :=
  Subst.sat_applyFormula_iff substSwap3 formula3 _

/-! ### 2. Strict separation witness: `IsPR Γ C ∧ ¬ IsRATClause C Γ` (`Fin 2`) -/

private def gammaPR : ClauseSet (Fin 2) :=
  {{(0, true), (1, true)}, {(0, false), (1, false)}}

private def clausePR : Finset (Literal (Fin 2)) := {(0, true)}

private def alphaPR : PartialAssign (Fin 2)
  | 0 => some true
  | 1 => some false

private lemma isNontaut_singleton {V : Type*} (l : Literal V) :
    IsNontaut ({l} : Finset (Literal V)) := by
  rw [isNontaut_iff]
  intro m hm hmn
  rw [mem_singleton] at hm hmn
  subst hm
  rcases m with ⟨v, b⟩
  cases b <;> simp [Std.Sat.Literal.negate] at hmn

theorem pr_not_rat_witness :
    IsPR gammaPR clausePR ∧ ¬ IsRATClause clausePR gammaPR := by
  constructor
  · refine isPR_iff.mpr ⟨alphaPR, isPRWith_iff.mpr ⟨isNontaut_singleton _,
      satisfiesClause_iff.mpr ⟨(0, true), mem_singleton_self _, satisfiesLit_iff.mpr rfl⟩,
      fun D hD hunsat => ?_⟩⟩
    exfalso
    simp only [gammaPR, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact hunsat (satisfiesClause_iff.mpr ⟨(0, true), by simp, satisfiesLit_iff.mpr rfl⟩)
    · exact hunsat (satisfiesClause_iff.mpr ⟨(1, false), by simp, satisfiesLit_iff.mpr rfl⟩)
  · intro hrat
    obtain ⟨p, hp⟩ := isRATClause_iff.mp hrat
    obtain ⟨-, hpC, himp⟩ := isRAT_iff.mp hp
    have hpeq : p = (0, true) := mem_singleton.mp hpC
    subst hpeq
    have hup := himp {(0, false), (1, false)} (by simp [gammaPR]) (by simp [Std.Sat.Literal.negate])
    let σ : Fin 2 → Bool := fun i => i == 1
    have hσ : gammaPR.Sat σ := by
      intro D hD
      simp only [gammaPR, mem_insert, mem_singleton] at hD
      rcases hD with rfl | rfl
      · exact ⟨(1, true), by simp, by simp [σ]⟩
      · exact ⟨(0, false), by simp, by simp [σ]⟩
    obtain ⟨l, hl, hsatl⟩ := hup.sat_of_sat hσ
    simp only [clausePR, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase,
      mem_insert, mem_singleton] at hl
    rcases hl with ⟨hne, rfl⟩ | ⟨hne, rfl | rfl⟩
    · exact hne rfl
    · exact hne rfl
    · simp [σ] at hsatl

/-! ### 3. Strict separation witness: `IsSR Γ C ∧ ¬ IsPR Γ C` (`Fin 5`) -/

private def negHalfSR : ClauseSet (Fin 5) :=
  {{(0, true), (1, true), (2, true)},
   {(0, true), (1, true), (2, false)},
   {(0, true), (1, false), (2, true)},
   {(0, true), (1, false), (2, false)}}

private def posHalfSR : ClauseSet (Fin 5) :=
  {{(0, false), (3, true), (4, true)},
   {(0, false), (3, true), (4, false)},
   {(0, false), (3, false), (4, true)},
   {(0, false), (3, false), (4, false)}}

private def gammaSR : ClauseSet (Fin 5) := negHalfSR ∪ posHalfSR

private def clauseSR : Finset (Literal (Fin 5)) := {(0, true)}

private def tauSR : Subst (Fin 5)
  | 0 => some (.const true)
  | 1 => none
  | 2 => none
  | 3 => some (.lit (1, true))
  | 4 => some (.lit (2, true))

private lemma mem_restrictFormula_neg_gammaSR {b₁ b₂ : Bool} :
    ({(1, b₁), (2, b₂)} : Finset (Literal (Fin 5))) ∈
      restrictFormula (negAssign clauseSR) gammaSR := by
  have hnt : IsNontaut clauseSR := isNontaut_singleton _
  have hneg0 : negAssign clauseSR 0 = some false :=
    satisfiesLit_iff.mp ((satisfiesLit_negAssign_iff hnt (l := (0, false))).mpr
      (mem_singleton_self _))
  have hneg1 : negAssign clauseSR 1 = none := by
    cases h : negAssign clauseSR 1 with
    | none => rfl
    | some b =>
      have hm := (satisfiesLit_negAssign_iff hnt (l := (1, b))).mp (satisfiesLit_iff.mpr h)
      simp [clauseSR, Std.Sat.Literal.negate] at hm
  have hneg2 : negAssign clauseSR 2 = none := by
    cases h : negAssign clauseSR 2 with
    | none => rfl
    | some b =>
      have hm := (satisfiesLit_negAssign_iff hnt (l := (2, b))).mp (satisfiesLit_iff.mpr h)
      simp [clauseSR, Std.Sat.Literal.negate] at hm
  refine mem_restrictFormula.mpr ⟨{(0, true), (1, b₁), (2, b₂)}, ?_, ?_, ?_⟩
  · cases b₁ <;> cases b₂ <;> simp [gammaSR, negHalfSR]
  · intro hsat
    obtain ⟨l, hl, hlsat⟩ := satisfiesClause_iff.mp hsat
    rw [satisfiesLit_iff] at hlsat
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp [hneg0] at hlsat
    · simp [hneg1] at hlsat
    · simp [hneg2] at hlsat
  · ext l
    simp only [mem_restrictClause, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · simp [hneg0] at hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by simp [hneg1]⟩
      · exact ⟨Or.inr (Or.inr rfl), by simp [hneg2]⟩

private lemma tauSR_applyClause_pos (b₃ b₄ : Bool) :
    tauSR.applyClause {(0, false), (3, b₃), (4, b₄)} = {(1, b₃), (2, b₄)} := by
  ext m
  rw [Subst.mem_applyClause]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨l, rfl | rfl | rfl, h⟩
    · rw [Subst.applyLit_of_some (val := .const true) rfl] at h
      simp at h
    · rw [Subst.applyLit_of_some (val := .lit (1, true)) rfl] at h
      cases b₃ <;> simp_all [Std.Sat.Literal.negate]
    · rw [Subst.applyLit_of_some (val := .lit (2, true)) rfl] at h
      cases b₄ <;> simp_all [Std.Sat.Literal.negate]
  · rintro (rfl | rfl)
    · refine ⟨(3, b₃), Or.inr (Or.inl rfl), ?_⟩
      rw [Subst.applyLit_of_some (val := .lit (1, true)) rfl]
      cases b₃ <;> simp [Std.Sat.Literal.negate]
    · refine ⟨(4, b₄), Or.inr (Or.inr rfl), ?_⟩
      rw [Subst.applyLit_of_some (val := .lit (2, true)) rfl]
      cases b₄ <;> simp [Std.Sat.Literal.negate]

theorem isSRWith_gammaSR : IsSRWith gammaSR clauseSR tauSR := by
  refine isSRWith_iff.mpr ⟨isNontaut_singleton _,
    Subst.satisfiesClause_iff.mpr (Or.inl ⟨(0, true), mem_singleton_self _,
      Subst.applyLit_of_some (val := .const true) rfl⟩),
    fun D hD hunsat => ?_⟩
  rcases mem_union.mp hD with hneg | hpos
  · exfalso
    have h0 : (0, true) ∈ D := by
      simp only [negHalfSR, mem_insert, mem_singleton] at hneg
      rcases hneg with rfl | rfl | rfl | rfl <;> simp
    exact hunsat (Subst.satisfiesClause_iff.mpr (Or.inl ⟨(0, true), h0,
      Subst.applyLit_of_some (val := .const true) rfl⟩))
  · simp only [posHalfSR, mem_insert, mem_singleton] at hpos
    rcases hpos with rfl | rfl | rfl | rfl <;>
      · rw [tauSR_applyClause_pos]
        exact unitPropDerives_of_mem_of_subset mem_restrictFormula_neg_gammaSR Subset.rfl

private def srInv (b₃ b₄ : Bool) (E : Finset (Literal (Fin 5))) : Prop :=
  2 ≤ (E.filter fun l => l.1 = 1 ∨ l.1 = 2).card ∨
    ∃ l ∈ E, (l.1 = 3 ∧ l.2 = !b₃) ∨ (l.1 = 4 ∧ l.2 = !b₄)

private lemma srInv_unit_step {b₃ b₄ : Bool} {Φ : ClauseSet (Fin 5)} {R : Finset (Literal (Fin 5))}
    (hΦ : ∀ E ∈ Φ, srInv b₃ b₄ E) (hstep : IsUnitResStep Φ R) : srInv b₃ b₄ R := by
  rcases isUnitResStep_iff.mp hstep with ⟨D₁, hD₁, D₂, hD₂, x, hcard, hRes⟩ | ⟨D, hD, hW⟩
  · obtain ⟨hx₁, hx₂, -, rfl⟩ := isResolvent_iff.mp hRes
    have hside : ∀ (U V : Finset (Literal (Fin 5))) (bU : Bool),
        U.card = 1 → (x, bU) ∈ U → (x, !bU) ∈ V → srInv b₃ b₄ U → srInv b₃ b₄ V →
        srInv b₃ b₄ (V.erase (x, !bU)) := by
      intro U V bU hUcard hxU _ hU hV
      have hU2 : ∃ l ∈ U, (l.1 = 3 ∧ l.2 = !b₃) ∨ (l.1 = 4 ∧ l.2 = !b₄) :=
        hU.resolve_left fun h => by
          have := (card_filter_le U (fun l => l.1 = 1 ∨ l.1 = 2)).trans hUcard.le
          omega
      obtain ⟨l, hlU, hlgood⟩ := hU2
      have hleq : l = (x, bU) := (Finset.card_eq_one.mp hUcard).elim fun a ha => by
        rw [ha, mem_singleton] at hlU hxU
        exact hlU.trans hxU.symm
      subst hleq
      rcases hV with hV1 | ⟨m, hmV, hmgood⟩
      · left
        have hsub : V.filter (fun l => l.1 = 1 ∨ l.1 = 2) ⊆
            (V.erase (x, !bU)).filter (fun l => l.1 = 1 ∨ l.1 = 2) := by
          intro q hq
          obtain ⟨hqV, hq12⟩ := mem_filter.mp hq
          refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hqV⟩, hq12⟩
          rintro rfl
          rcases hlgood with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hq12
        exact hV1.trans (card_le_card hsub)
      · right
        refine ⟨m, mem_erase.mpr ⟨?_, hmV⟩, hmgood⟩
        rintro rfl
        rcases hlgood with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hmgood with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · cases bU <;> simp_all
        · cases h2
        · cases h2
        · cases bU <;> simp_all
    rcases hcard with hc₁ | hc₂
    · rcases hside D₁ D₂ true hc₁ hx₁ hx₂ (hΦ D₁ hD₁) (hΦ D₂ hD₂) with h1 | ⟨m, hm, hg⟩
      · exact Or.inl (h1.trans (card_le_card (filter_subset_filter _ subset_union_right)))
      · exact Or.inr ⟨m, mem_union_right _ hm, hg⟩
    · rcases hside D₂ D₁ false hc₂ hx₂ hx₁ (hΦ D₂ hD₂) (hΦ D₁ hD₁) with h1 | ⟨m, hm, hg⟩
      · exact Or.inl (h1.trans (card_le_card (filter_subset_filter _ subset_union_left)))
      · exact Or.inr ⟨m, mem_union_left _ hm, hg⟩
  · rcases hΦ D hD with h1 | ⟨m, hm, hg⟩
    · exact Or.inl (h1.trans (card_le_card (filter_subset_filter _ (isWeakening_iff.mp hW).1)))
    · exact Or.inr ⟨m, (isWeakening_iff.mp hW).1 hm, hg⟩

private lemma not_unitPropDerives_gammaSR_neg (b₃ b₄ : Bool) :
    ¬ UnitPropDerives (restrictFormula (negAssign clauseSR) gammaSR) {(3, b₃), (4, b₄)} := by
  intro hup
  obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp hup
  obtain ⟨cs, -, -, hderiv, hbot⟩ := (isUnitPropProof_iff.mp hpf).exists_trace
  set Ψ : ClauseSet (Fin 5) :=
    restrictFormula (negAssign clauseSR) gammaSR ∪
      ({(3, b₃), (4, b₄)} : Finset (Literal (Fin 5))).image fun l => {l.negate}
  have hΨ : ∀ E ∈ Ψ, srInv b₃ b₄ E := by
    intro E hE
    rcases mem_union.mp hE with hR | hU
    · obtain ⟨C, hC, hunsat, rfl⟩ := mem_restrictFormula.mp hR
      have hnt : IsNontaut clauseSR := isNontaut_singleton _
      have hneg0 : negAssign clauseSR 0 = some false :=
        satisfiesLit_iff.mp ((satisfiesLit_negAssign_iff hnt (l := (0, false))).mpr
          (mem_singleton_self _))
      have hneg_ne0 : ∀ i : Fin 5, i ≠ 0 → negAssign clauseSR i = none := by
        intro i hi
        cases h : negAssign clauseSR i with
        | none => rfl
        | some b =>
          have hm := (satisfiesLit_negAssign_iff hnt (l := (i, b))).mp (satisfiesLit_iff.mpr h)
          simp only [clauseSR, mem_singleton] at hm
          exact absurd (congrArg Prod.fst hm) hi
      rcases mem_union.mp hC with hCneg | hCpos
      · left
        have h12 : ∀ b₁ b₂ : Bool,
            2 ≤ ((restrictClause (negAssign clauseSR) {(0, true), (1, b₁), (2, b₂)}).filter
              fun l => l.1 = 1 ∨ l.1 = 2).card := by
          intro b₁ b₂
          have hsub : ({(1, b₁), (2, b₂)} : Finset (Literal (Fin 5))) ⊆
              (restrictClause (negAssign clauseSR) {(0, true), (1, b₁), (2, b₂)}).filter
                fun l => l.1 = 1 ∨ l.1 = 2 := by
            intro l hl
            simp only [mem_insert, mem_singleton] at hl
            rcases hl with rfl | rfl
            · exact mem_filter.mpr
                ⟨mem_restrictClause.mpr ⟨by simp, by simp [hneg_ne0 1 (by decide)]⟩, Or.inl rfl⟩
            · exact mem_filter.mpr
                ⟨mem_restrictClause.mpr ⟨by simp, by simp [hneg_ne0 2 (by decide)]⟩, Or.inr rfl⟩
          have hcard2 : ({(1, b₁), (2, b₂)} : Finset (Literal (Fin 5))).card = 2 :=
            card_pair (by intro h; cases h)
          exact hcard2 ▸ card_le_card hsub
        simp only [negHalfSR, mem_insert, mem_singleton] at hCneg
        rcases hCneg with rfl | rfl | rfl | rfl <;> exact h12 _ _
      · exfalso
        have h0 : (0, false) ∈ C := by
          simp only [posHalfSR, mem_insert, mem_singleton] at hCpos
          rcases hCpos with rfl | rfl | rfl | rfl <;> simp
        exact hunsat (satisfiesClause_iff.mpr ⟨(0, false), h0, satisfiesLit_iff.mpr hneg0⟩)
    · obtain ⟨l, hl, rfl⟩ := mem_image.mp hU
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Or.inr ⟨(3, !b₃), mem_singleton_self _, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨(4, !b₄), mem_singleton_self _, Or.inr ⟨rfl, rfl⟩⟩
  have hall : ∀ k ≤ cs.length, ∀ E ∈ Ψ ∪ (cs.take k).toFinset, srInv b₃ b₄ E := by
    intro k
    induction k with
    | zero =>
      intro _ E hE
      simpa using hΨ E (by simpa using hE)
    | succ k ih =>
      intro hk E hE
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      rw [union_toFinset_take_succ Ψ cs hlt] at hE
      rcases mem_insert.mp hE with rfl | hE'
      · exact srInv_unit_step (ih (Nat.le_of_lt hlt)) (isClauseDerivation_iff.mp hderiv k hlt)
      · exact ih (Nat.le_of_lt hlt) E hE'
  have hbot_inv := hall cs.length le_rfl ∅ (by simpa using hbot)
  simp [srInv] at hbot_inv

/-- Strict separation witness: `clauseSR` is substitution redundant (`SR`) with respect to
`gammaSR`, but is NOT propagation redundant (`PR`) with respect to `gammaSR`. -/
theorem sr_not_pr_witness :
    IsSR gammaSR clauseSR ∧ ¬ IsPR gammaSR clauseSR := by
  refine ⟨isSR_iff.mpr ⟨tauSR, isSRWith_gammaSR⟩, fun hpr => ?_⟩
  obtain ⟨α, hα⟩ := isPR_iff.mp hpr
  obtain ⟨-, hsatC, himp⟩ := isPRWith_iff.mp hα
  have hα0 : α 0 = some true := by
    obtain ⟨l, hl, hs⟩ := satisfiesClause_iff.mp hsatC
    rw [mem_singleton.mp hl] at hs
    exact satisfiesLit_iff.mp hs
  let b₃ : Bool := !(α 3).getD false
  let b₄ : Bool := !(α 4).getD false
  let D : Finset (Literal (Fin 5)) := {(0, false), (3, b₃), (4, b₄)}
  have hD : D ∈ gammaSR := by
    change D ∈ negHalfSR ∪ posHalfSR
    refine mem_union_right _ ?_
    generalize hb₃ : b₃ = c₃
    generalize hb₄ : b₄ = c₄
    cases c₃ <;> cases c₄ <;> simp [D, hb₃, hb₄, posHalfSR]
  have hunsatD : ¬ SatisfiesClause α D := by
    intro hs
    obtain ⟨l, hl, hls⟩ := satisfiesClause_iff.mp hs
    rw [satisfiesLit_iff] at hls
    simp only [D, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · simp [hα0] at hls
    · cases h : α 3 <;> simp [b₃, h] at hls
    · cases h : α 4 <;> simp [b₄, h] at hls
  have hsub : restrictClause α D ⊆ {(3, b₃), (4, b₄)} := by
    intro l hl
    obtain ⟨hlD, hne⟩ := mem_restrictClause.mp hl
    simp only [D, mem_insert, mem_singleton] at hlD
    rcases hlD with rfl | rfl | rfl
    · simp [hα0] at hne
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  exact not_unitPropDerives_gammaSR_neg b₃ b₄ ((himp D hD hunsatD).weaken hsub)

/-! ### 4. Concrete `DPR⁻` (`Fin 2`) and `DSR⁻` (`Fin 5`) refutations with deletion -/

private def gammaUnsat2 : ClauseSet (Fin 2) :=
  {{(0, true), (1, true)}, {(0, true), (1, false)},
   {(0, false), (1, true)}, {(0, false), (1, false)}}

private def dprMinusSteps : List (RedundancyStep (Fin 2)) :=
  [.add {(0, true)}, .del {(0, true), (1, true)}, .add ∅]

private lemma unitProp_bot_of_unit_and_binary {V : Type*} [DecidableEq V]
    {Φ : ClauseSet V} {x y : V} (hxy : x ≠ y)
    (hx : ({(x, true)} : Finset (Literal V)) ∈ Φ)
    (h1 : ({(x, false), (y, true)} : Finset (Literal V)) ∈ Φ)
    (h2 : ({(x, false), (y, false)} : Finset (Literal V)) ∈ Φ) :
    UnitPropDerives Φ ∅ := by
  have hstep1 : IsUnitResStep Φ {(y, true)} :=
    isUnitResStep_iff.mpr (Or.inl ⟨{(x, true)}, hx, {(x, false), (y, true)}, h1, x,
      Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _, by simp, ?_, ?_⟩⟩)
  · have hstep2 : IsUnitResStep (Φ ∪ ([{(y, true)}] : List (Finset (Literal V))).toFinset)
        {(y, false)} :=
      isUnitResStep_iff.mpr (Or.inl ⟨{(x, true)}, mem_union_left _ hx,
        {(x, false), (y, false)}, mem_union_left _ h2, x, Or.inl (card_singleton _),
        isResolvent_iff.mpr ⟨mem_singleton_self _, by simp, ?_, ?_⟩⟩)
    · have hstep3 : IsUnitResStep (Φ ∪ [{(y, true)}, {(y, false)}].toFinset) ∅ :=
        isUnitResStep_iff.mpr (Or.inl ⟨{(y, true)}, by simp, {(y, false)}, by simp, y,
          Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _,
            mem_singleton_self _, by simpa using isNontaut_empty, by simp⟩⟩)
      have hderiv : IsClauseDerivation IsUnitResStep (Φ ∪ (∅ : Finset (Literal V)).image
          fun l => {l.negate}) ([{(y, true)}, {(y, false)}] ++ [∅]) := by
        simpa using (IsClauseDerivation.singleton hstep1).append
          (IsClauseDerivation.singleton hstep2) |>.append (IsClauseDerivation.singleton hstep3)
      exact unitPropDerives_iff.mpr ⟨traceOfClauses _ _,
        isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses hderiv (by simp))⟩
    · have heq : ({(x, true)} : Finset (Literal V)).erase (x, true) ∪
          ({(x, false), (y, false)} : Finset (Literal V)).erase (x, false) = {(y, false)} := by
        ext l
        simp only [mem_union, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro (⟨hne, rfl⟩ | ⟨hne, rfl | rfl⟩)
          · exact absurd rfl hne
          · exact absurd rfl hne
          · rfl
        · rintro rfl
          exact Or.inr ⟨fun h => hxy (congrArg Prod.fst h).symm, Or.inr rfl⟩
      exact heq.symm ▸ isNontaut_singleton _
    · ext l
      simp only [mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro rfl
        exact Or.inr ⟨fun h => hxy (congrArg Prod.fst h).symm, Or.inr rfl⟩
      · rintro (⟨hne, rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact absurd rfl hne
        · exact absurd rfl hne
        · rfl
  · have heq : ({(x, true)} : Finset (Literal V)).erase (x, true) ∪
        ({(x, false), (y, true)} : Finset (Literal V)).erase (x, false) = {(y, true)} := by
      ext l
      simp only [mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (⟨hne, rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact absurd rfl hne
        · exact absurd rfl hne
        · rfl
      · rintro rfl
        exact Or.inr ⟨fun h => hxy (congrArg Prod.fst h).symm, Or.inr rfl⟩
    exact heq.symm ▸ isNontaut_singleton _
  · ext l
    simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro rfl
      exact Or.inr ⟨fun h => hxy (congrArg Prod.fst h).symm, Or.inr rfl⟩
    · rintro (⟨hne, rfl⟩ | ⟨hne, rfl | rfl⟩)
      · exact absurd rfl hne
      · exact absurd rfl hne
      · rfl

private lemma dprMinus_step1 : IsPRStep gammaUnsat2 {(0, true)} := by
  refine isPRStep_iff.mpr (Or.inl ?_)
  let Ψ : ClauseSet (Fin 2) :=
    gammaUnsat2 ∪ ({(0, true)} : Finset (Literal (Fin 2))).image fun l => {l.negate}
  have h0 : ({(0, false)} : Finset (Literal (Fin 2))) ∈ Ψ := by
    simp [Ψ, Std.Sat.Literal.negate]
  have hstep1 : IsUnitResStep Ψ {(1, true)} :=
    isUnitResStep_iff.mpr (Or.inl ⟨{(0, true), (1, true)}, by simp [Ψ, gammaUnsat2],
      {(0, false)}, h0, 0, Or.inr (card_singleton _),
      isResolvent_iff.mpr ⟨by simp, mem_singleton_self _, ?_, ?_⟩⟩)
  · have hstep2 : IsUnitResStep (Ψ ∪ [{(1, true)}].toFinset) {(1, false)} :=
      isUnitResStep_iff.mpr (Or.inl ⟨{(0, true), (1, false)}, by simp [Ψ, gammaUnsat2],
        {(0, false)}, mem_union_left _ h0, 0, Or.inr (card_singleton _),
        isResolvent_iff.mpr ⟨by simp, mem_singleton_self _, ?_, ?_⟩⟩)
    · have hstep3 : IsUnitResStep (Ψ ∪ [{(1, true)}, {(1, false)}].toFinset) ∅ :=
        isUnitResStep_iff.mpr (Or.inl ⟨{(1, true)}, by simp, {(1, false)}, by simp, 1,
          Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _,
            mem_singleton_self _, by simpa using isNontaut_empty, by simp⟩⟩)
      have hderiv := ((IsClauseDerivation.singleton hstep1).append
        (IsClauseDerivation.singleton hstep2)).append (IsClauseDerivation.singleton hstep3)
      exact unitPropDerives_iff.mpr ⟨traceOfClauses Ψ _,
        isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses hderiv (by simp))⟩
    · have heq : ({(0, true), (1, false)} : Finset (Literal (Fin 2))).erase (0, true) ∪
          ({(0, false)} : Finset (Literal (Fin 2))).erase (0, false) = {(1, false)} := by
        decide
      rw [heq]
      exact isNontaut_singleton _
    · decide
  · have heq : ({(0, true), (1, true)} : Finset (Literal (Fin 2))).erase (0, true) ∪
        ({(0, false)} : Finset (Literal (Fin 2))).erase (0, false) = {(1, true)} := by
      decide
    rw [heq]
    exact isNontaut_singleton _
  · decide

theorem dprMinus_refutation_witness :
    IsDPRMinusProof gammaUnsat2 dprMinusSteps ∧
      ¬ gammaUnsat2.Satisfiable ∧
      sizeDPRMinus gammaUnsat2 ≤ 3 := by
  have h3 : IsPRStep ((insert {(0, true)} gammaUnsat2).erase {(0, true), (1, true)}) ∅ := by
    refine isPRStep_iff.mpr (Or.inl (unitProp_bot_of_unit_and_binary (x := (0 : Fin 2)) (y := 1)
      (by decide) ?_ ?_ ?_))
    · refine mem_erase.mpr ⟨by decide, mem_insert_self _ _⟩
    · refine mem_erase.mpr ⟨by decide, mem_insert_of_mem (by simp [gammaUnsat2])⟩
    · refine mem_erase.mpr ⟨by decide, mem_insert_of_mem (by simp [gammaUnsat2])⟩
  have hpf : IsDPRMinusProof gammaUnsat2 dprMinusSteps := by
    refine isDPRMinusProof_iff.mpr ⟨isDPRProof_iff.mpr (validDeletionProof_iff.mpr ⟨?_, ?_⟩), ?_⟩
    · exact validDeletionDerivation_cons_add.mpr ⟨dprMinus_step1,
        validDeletionDerivation_cons_del.mpr
          (validDeletionDerivation_cons_add.mpr ⟨h3, validDeletionDerivation_nil _ _⟩)⟩
    · simp [dprMinusSteps]
    · rw [stepsNoNewVars_iff]
      intro C hC v hv
      simp only [dprMinusSteps, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with h | h | h
      · cases h
        have hv0 : v = 0 := by
          obtain ⟨b, hb⟩ := mem_varsClause.mp hv
          exact congrArg Prod.fst (mem_singleton.mp hb)
        exact hv0 ▸ mem_varsFormula.mpr ⟨{(0, true), (1, true)}, by simp [gammaUnsat2],
          mem_varsClause.mpr ⟨true, by simp⟩⟩
      · cases h
      · cases h
        simp at hv
  exact ⟨hpf, hpf.not_formulaSat, sizeDPRMinus_le_of_proof hpf⟩

private def dsrMinusSteps : List (RedundancyStep (Fin 5)) :=
  [.add {(0, true)}, .del {(0, true), (1, true), (2, true)}, .add {(3, true)}, .add ∅]

private lemma unitProp_resolve_triple_to_pair {Φ : ClauseSet (Fin 5)} {b₃ b₄ : Bool}
    (h0 : ({(0, true)} : Finset (Literal (Fin 5))) ∈ Φ)
    (hC : ({(0, false), (3, b₃), (4, b₄)} : Finset (Literal (Fin 5))) ∈ Φ) :
    IsUnitResStep Φ {(3, b₃), (4, b₄)} := by
  refine isUnitResStep_iff.mpr (Or.inl ⟨{(0, true)}, h0, {(0, false), (3, b₃), (4, b₄)}, hC, 0,
    Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _, by simp, ?_, ?_⟩⟩)
  · have heq : ({(0, true)} : Finset (Literal (Fin 5))).erase (0, true) ∪
        ({(0, false), (3, b₃), (4, b₄)} : Finset (Literal (Fin 5))).erase (0, false) =
        {(3, b₃), (4, b₄)} := by
      cases b₃ <;> cases b₄ <;> decide
    rw [heq]
    cases b₃ <;> cases b₄ <;> decide
  · cases b₃ <;> cases b₄ <;> decide

private lemma dsrMinus_step3 (Φ₁ : ClauseSet (Fin 5))
    (hΦ₁_0 : ({(0, true)} : Finset (Literal (Fin 5))) ∈ Φ₁)
    (hΦ₁_pos : ∀ b₃ b₄ : Bool, ({(0, false), (3, b₃), (4, b₄)} : Finset (Literal (Fin 5))) ∈ Φ₁) :
    IsSRStep Φ₁ {(3, true)} := by
  refine isSRStep_iff.mpr (Or.inl ?_)
  let Ψ : ClauseSet (Fin 5) :=
    Φ₁ ∪ ({(3, true)} : Finset (Literal (Fin 5))).image fun l => {l.negate}
  have hd1 : IsUnitResStep Ψ {(3, true), (4, true)} :=
    unitProp_resolve_triple_to_pair (mem_union_left _ hΦ₁_0) (mem_union_left _ (hΦ₁_pos true true))
  have hd2 : IsUnitResStep (Ψ ∪ [{(3, true), (4, true)}].toFinset) {(3, true), (4, false)} :=
    unitProp_resolve_triple_to_pair (mem_union_left _ (mem_union_left _ hΦ₁_0))
      (mem_union_left _ (mem_union_left _ (hΦ₁_pos true false)))
  have hneg3 : ({(3, false)} : Finset (Literal (Fin 5))) ∈ Ψ := by
    simp [Ψ, Std.Sat.Literal.negate]
  have hd3 : IsUnitResStep (Ψ ∪ [{(3, true), (4, true)}, {(3, true), (4, false)}].toFinset)
      {(4, true)} := by
    have hnt3 : IsNontaut
        (({(3, true), (4, true)} : Finset (Literal (Fin 5))).erase (3, true) ∪
          ({(3, false)} : Finset (Literal (Fin 5))).erase (3, false)) := by decide
    exact isUnitResStep_iff.mpr (Or.inl ⟨{(3, true), (4, true)}, by simp, {(3, false)},
      mem_union_left _ hneg3, 3, Or.inr (card_singleton _),
      isResolvent_iff.mpr ⟨by simp, mem_singleton_self _, hnt3, by decide⟩⟩)
  have hd4 : IsUnitResStep
      (Ψ ∪ [{(3, true), (4, true)}, {(3, true), (4, false)}, {(4, true)}].toFinset)
      {(4, false)} := by
    have hnt4 : IsNontaut
        (({(3, true), (4, false)} : Finset (Literal (Fin 5))).erase (3, true) ∪
          ({(3, false)} : Finset (Literal (Fin 5))).erase (3, false)) := by decide
    exact isUnitResStep_iff.mpr (Or.inl ⟨{(3, true), (4, false)}, by simp, {(3, false)},
      mem_union_left _ hneg3, 3, Or.inr (card_singleton _),
      isResolvent_iff.mpr ⟨by simp, mem_singleton_self _, hnt4, by decide⟩⟩)
  have hd5 : IsUnitResStep
      (Ψ ∪ [{(3, true), (4, true)}, {(3, true), (4, false)}, {(4, true)}, {(4, false)}].toFinset)
      ∅ :=
    isUnitResStep_iff.mpr (Or.inl ⟨{(4, true)}, by simp, {(4, false)}, by simp, 4,
      Or.inl (card_singleton _), isResolvent_iff.mpr ⟨mem_singleton_self _, mem_singleton_self _,
        by simpa using isNontaut_empty, by simp⟩⟩)
  have hall := ((((IsClauseDerivation.singleton hd1).append
    (IsClauseDerivation.singleton hd2)).append (IsClauseDerivation.singleton hd3)).append
    (IsClauseDerivation.singleton hd4)).append (IsClauseDerivation.singleton hd5)
  exact unitPropDerives_iff.mpr ⟨traceOfClauses Ψ _,
    isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses hall (by simp))⟩

private lemma dsrMinus_step4 (Φ₁ : ClauseSet (Fin 5))
    (hΦ₁_0 : ({(0, true)} : Finset (Literal (Fin 5))) ∈ Φ₁)
    (hΦ₁_pos : ∀ b₃ b₄ : Bool, ({(0, false), (3, b₃), (4, b₄)} : Finset (Literal (Fin 5))) ∈ Φ₁) :
    IsSRStep (insert {(3, true)} Φ₁) ∅ := by
  refine isSRStep_iff.mpr (Or.inl ?_)
  let Ψ₂ : ClauseSet (Fin 5) := insert {(3, true)} Φ₁
  have hd1 : IsUnitResStep Ψ₂ {(3, false), (4, true)} :=
    unitProp_resolve_triple_to_pair (mem_insert_of_mem hΦ₁_0)
      (mem_insert_of_mem (hΦ₁_pos false true))
  have hd2 : IsUnitResStep (Ψ₂ ∪ [{(3, false), (4, true)}].toFinset) {(3, false), (4, false)} :=
    unitProp_resolve_triple_to_pair (mem_union_left _ (mem_insert_of_mem hΦ₁_0))
      (mem_union_left _ (mem_insert_of_mem (hΦ₁_pos false false)))
  have hbot : UnitPropDerives (Ψ₂ ∪ [{(3, false), (4, true)}, {(3, false), (4, false)}].toFinset)
      ∅ :=
    unitProp_bot_of_unit_and_binary (x := (3 : Fin 5)) (y := 4) (by decide)
      (mem_union_left _ (mem_insert_self _ _)) (by simp) (by simp)
  obtain ⟨pf, hpf⟩ := unitPropDerives_iff.mp hbot
  obtain ⟨cs, -, -, hcs, hbot'⟩ := (isUnitPropProof_iff.mp hpf).exists_trace
  have hcs' : IsClauseDerivation IsUnitResStep
      (Ψ₂ ∪ [{(3, false), (4, true)}, {(3, false), (4, false)}].toFinset) cs := by
    simpa using hcs
  have hall := ((IsClauseDerivation.singleton hd1).append
    (IsClauseDerivation.singleton hd2)).append hcs'
  have hbot'' : (∅ : Finset (Literal (Fin 5))) ∈
      (Ψ₂ ∪ (∅ : Finset (Literal (Fin 5))).image fun l => {l.negate}) ∪
        ([{(3, false), (4, true)}, {(3, false), (4, false)}] ++ cs).toFinset := by
    rw [image_empty, union_empty, List.toFinset_append, ← union_assoc]
    simpa using hbot'
  exact unitPropDerives_iff.mpr ⟨traceOfClauses _ _,
    isUnitPropProof_iff.mpr (isClauseProof_traceOfClauses (by simpa using hall) hbot'')⟩

/-- Concrete 4-step `DSR⁻` refutation of `gammaSR` combining the strict-`SR` step `{(0, true)}`,
clause deletion, and two unit-propagation (`AT`) steps with no new variables. -/
theorem dsrMinus_refutation_witness :
    IsDSRMinusProof gammaSR dsrMinusSteps ∧
      ¬ gammaSR.Satisfiable ∧
      sizeDSRMinus gammaSR ≤ 4 := by
  let Φ₁ : ClauseSet (Fin 5) :=
    (insert {(0, true)} gammaSR).erase {(0, true), (1, true), (2, true)}
  have hΦ₁_0 : ({(0, true)} : Finset (Literal (Fin 5))) ∈ Φ₁ :=
    mem_erase.mpr ⟨by decide, mem_insert_self _ _⟩
  have hΦ₁_pos : ∀ b₃ b₄ : Bool,
      ({(0, false), (3, b₃), (4, b₄)} : Finset (Literal (Fin 5))) ∈ Φ₁ :=
    fun b₃ b₄ => mem_erase.mpr ⟨by cases b₃ <;> cases b₄ <;> decide,
      mem_insert_of_mem (mem_union_right _ (by cases b₃ <;> cases b₄ <;> simp [posHalfSR]))⟩
  have hpf : IsDSRMinusProof gammaSR dsrMinusSteps := by
    refine isDSRMinusProof_iff.mpr ⟨isDSRProof_iff.mpr (validDeletionProof_iff.mpr ⟨?_, ?_⟩), ?_⟩
    · exact validDeletionDerivation_cons_add.mpr
        ⟨isSRStep_iff.mpr (Or.inr (isSR_iff.mpr ⟨tauSR, isSRWith_gammaSR⟩)),
        validDeletionDerivation_cons_del.mpr
          (validDeletionDerivation_cons_add.mpr ⟨dsrMinus_step3 Φ₁ hΦ₁_0 hΦ₁_pos,
            validDeletionDerivation_cons_add.mpr
              ⟨dsrMinus_step4 Φ₁ hΦ₁_0 hΦ₁_pos, validDeletionDerivation_nil _ _⟩⟩)⟩
    · simp [dsrMinusSteps]
    · rw [stepsNoNewVars_iff]
      intro C hC v hv
      simp only [dsrMinusSteps, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with h | h | h | h
      · cases h
        have hv0 : v = 0 := congrArg Prod.fst (mem_singleton.mp (mem_varsClause.mp hv).choose_spec)
        exact hv0 ▸ mem_varsFormula.mpr ⟨{(0, true), (1, true), (2, true)},
          mem_union_left _ (by simp [negHalfSR]), mem_varsClause.mpr ⟨true, by simp⟩⟩
      · cases h
      · cases h
        have hv3 : v = 3 := congrArg Prod.fst (mem_singleton.mp (mem_varsClause.mp hv).choose_spec)
        exact hv3 ▸ mem_varsFormula.mpr ⟨{(0, false), (3, true), (4, true)},
          mem_union_right _ (by simp [posHalfSR]), mem_varsClause.mpr ⟨true, by simp⟩⟩
      · cases h
        simp at hv
  exact ⟨hpf, hpf.not_formulaSat, sizeDSRMinus_le_of_proof hpf⟩

/-! ### 5. `V = Empty` boundary tests and size hierarchy -/

example : IsDRATMinusProof ({∅} : ClauseSet Empty) [] ∧
    IsDPRMinusProof ({∅} : ClauseSet Empty) [] ∧
    IsDSRMinusProof ({∅} : ClauseSet Empty) [] ∧
    sizeDSR ({∅} : ClauseSet Empty) = 0 ∧
    ¬ ({∅} : ClauseSet Empty).Satisfiable := by
  have hdrat : IsDRATMinusProof ({∅} : ClauseSet Empty) [] :=
    isDRATMinusProof_iff.mpr ⟨isDRATProof_iff.mpr (validDeletionProof_iff.mpr
      ⟨validDeletionDerivation_nil _ _, by simp⟩),
      stepsNoNewVars_iff.mpr fun _ h => by simp at h⟩
  have hdpr := hdrat.isDPRMinusProof
  have hdsr := hdpr.isDSRMinusProof
  have hsize : sizeDSR ({∅} : ClauseSet Empty) = 0 :=
    le_antisymm (by simpa using sizeDSR_le_of_proof hdsr.isDSRProof) bot_le
  exact ⟨hdrat, hdpr, hdsr, hsize, hdsr.not_formulaSat⟩

example : (∅ : ClauseSet Empty).Satisfiable ∧
    ¬ ∃ steps, IsDSRProof (∅ : ClauseSet Empty) steps :=
  ⟨⟨Empty.elim, ClauseSet.sat_empty⟩, fun ⟨_, hpf⟩ =>
    hpf.not_formulaSat ⟨Empty.elim, ClauseSet.sat_empty⟩⟩

example : sizeDSR gammaSR ≤ sizeDPR gammaSR ∧
    sizeDPR gammaSR ≤ sizeDRAT gammaSR ∧
    sizeDRAT gammaSR ≤ sizeRes gammaSR ∧
    sizeDPRMinus gammaSR ≤ sizeSBCNoNew gammaSR :=
  ⟨sizeDSR_le_sizeDPR gammaSR, sizeDPR_le_sizeDRAT gammaSR,
    sizeDRAT_le_sizeRes gammaSR, sizeDPRMinus_le_sizeSBCNoNew gammaSR⟩

/-! ### 6. Axiom audits (std-3 only) -/

/--
info: 'Cslib.Logic.PL.Redundancy.Subst.sat_applyFormula_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.Subst.sat_applyFormula_iff

/--
info: 'Cslib.Logic.PL.Redundancy.isPRWith_iff_isSRWith_ofPartialAssign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.isPRWith_iff_isSRWith_ofPartialAssign

/--
info: 'Cslib.Logic.PL.Redundancy.IsSR.equisatisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.IsSR.equisatisfiable

/--
info: 'Cslib.Logic.PL.Redundancy.IsRAT.isPR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.IsRAT.isPR

/--
info: 'Cslib.Logic.PL.Redundancy.IsSBC.isPR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.IsSBC.isPR

/--
info: 'Cslib.Logic.PL.Redundancy.IsDSRProof.not_formulaSat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.IsDSRProof.not_formulaSat

/--
info: 'Cslib.Logic.PL.Redundancy.IsERProof.exists_isDSRProof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.IsERProof.exists_isDSRProof

/--
info: 'Cslib.Logic.PL.Redundancy.sizeDSR_le_sizeDPR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.Redundancy.sizeDSR_le_sizeDPR

end Cslib.Logic.PL.Tests.RedundancySubstitution
