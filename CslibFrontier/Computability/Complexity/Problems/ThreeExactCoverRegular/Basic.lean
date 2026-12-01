/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCoverRegular.Gadgets

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.Blocks
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sigma
import Mathlib.Tactic.IntervalCases

/-!
# 3-Regular Exact Cover by 3-Sets (`3XC-3`)

Formalizes `ThreeExactCoverRegular` in the ordered-list occurrence model (a list `C` of `3`-element
lists with `C.Nodup`, where every element of `C.flatten` occurs in exactly `3` entries of `C`) and
proves `ThreeExactCoverRegular_npComplete` via a polynomial-time reduction from
`PositiveOneInExactThreeSATThree` that is linear in triple count (`C.length = 21 * φ.length`).

Because `C.Nodup` compares ordered lists rather than underlying sets, distinct permutations of the
same `3`-element set count as distinct entries of `C` (for example,
`[[0, 1, 2], [1, 2, 0], [2, 0, 1]] ∈ ThreeExactCoverRegular`). Every simple `3`-regular exact-cover
instance embeds into this model by fixing an ordering of each triple.

## Main definitions

- `Cslib.Complexity.ThreeExactCoverRegular`: `3`-regular exact cover by `3`-sets (ordered-list
  occurrence model).
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg`: polynomial-time reduction linear in triple
  count (`21 * φ.length` triples for nonempty syntactically valid inputs).

## Main results

- `Cslib.Complexity.ThreeExactCoverRegular_mem_NP`: membership in `NP` under `encNatSetList`.
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg_regular`: exact `3`-regularity and exact
  `21 * φ.length` triple count on nonempty syntactically valid inputs.
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg_always_regular`: exact `3`-regularity on all
  inputs.
- `Cslib.Complexity.ThreeExactCoverRegular.reduce3Reg_mem_iff`: correctness of the reduction.
- `Cslib.Complexity.ThreeExactCoverRegular_npComplete`: `NP`-completeness under `encNatSetList`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- **3-regular Exact Cover by 3-sets** (`3XC-3`, ordered-list occurrence model): a list `C` of
distinct `3`-element lists (`C.Nodup`, each `S ∈ C` having `S.length = 3` and `S.Nodup`) such that
every element of `C.flatten` occurs in exactly `3` entries of `C`, admitting an exact cover
`D ⊆ C`. Because `C.Nodup` is list equality, distinct permutations of the same `3`-element set
count as distinct entries; simple `3`-regular exact cover further requires
`(C.map List.toFinset).Nodup`. -/
@[expose] def ThreeExactCoverRegular : Set (List (List ℕ)) :=
  {C | C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    ∃ D : Finset (List ℕ), IsExactCover C D}

namespace ThreeExactCoverRegular

/-- A fixed `9`-element, `9`-set, `3`-regular YES-instance (`3 × 3` grid rows, columns, and
cyclic diagonals). -/
private def yesInstance : List (List ℕ) :=
  [[0, 1, 2], [3, 4, 5], [6, 7, 8],
   [0, 3, 6], [1, 4, 7], [2, 5, 8],
   [0, 4, 8], [1, 5, 6], [2, 3, 7]]

/-- A fixed `6`-element, `6`-set, `3`-regular NO-instance (no two sets are disjoint). -/
private def noInstance : List (List ℕ) :=
  [[0, 1, 3], [0, 1, 4], [0, 2, 5], [1, 2, 5], [2, 3, 4], [3, 4, 5]]

/-- Exact variable-gadget offset `base` for the `idx`-th distinct variable of `φ`:
`3 * φ.length + 6 * ∑_{r < idx} (occ φ v_r).length`. -/
private def varBase (φ : CNF ℕ) (idx : ℕ) : ℕ :=
  3 * φ.length +
    6 * ((φ.distinctVars.take idx).flatMap (ThreeExactCover.occ φ)).length

/-- Polynomial-time reduction from `PositiveOneInExactThreeSATThree` to `ThreeExactCoverRegular`,
linear in triple count (`21 * φ.length` triples for nonempty valid inputs). -/
def reduce3Reg (φ : CNF ℕ) : List (List ℕ) :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    if φ.isEmpty then yesInstance
    else φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  else noInstance

/-! ### Polynomial-time computability of `reduce3Reg` -/

open ComputableInPolyTime

attribute [local fun_prop] ThreeExactCover.computableInPolyTime_occ
  ThreeExactCover.computableInPolyTime_isTriple computableInPolyTime_varGadget

private theorem computableInPolyTime_varBase :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ varBase p.1 p.2)
      (encPair encCNF encUnary) encUnary := by
  unfold varBase
  have htake : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.distinctVars.take p.2)
      (encPair encCNF encUnary) (encList encNat) := by
    fun_prop
  have hq : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ ↦ (q.1.1, q.2))
      (encPair (encPair encCNF encUnary) encNat) (encPair encCNF encNat) := by
    fun_prop
  have hflat : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ (p.1.distinctVars.take p.2).flatMap (ThreeExactCover.occ p.1))
      (encPair encCNF encUnary) (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput htake (ThreeExactCover.computableInPolyTime_occ.comp hq)
  have hlen : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ ((p.1.distinctVars.take p.2).flatMap (ThreeExactCover.occ p.1)).length)
      (encPair encCNF encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hflat
  have h6 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        6 * ((p.1.distinctVars.take p.2).flatMap (ThreeExactCover.occ p.1)).length)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (.const 6) hlen
  have h3 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 3 * p.1.length)
      (encPair encCNF encUnary) encUnary := by
    unfold encCNF
    fun_prop
  exact ComputableInPolyTime.unary_add' h3 h6

/-- The triple-count-linear reduction `reduce3Reg` is computable in polynomial time. -/
theorem computableInPolyTime_reduce3Reg :
    ComputableInPolyTime reduce3Reg encCNF encNatSetList := by
  unfold reduce3Reg
  have hbase_bin : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × ℕ) ↦ varBase p.1 p.2.2)
      (encPair encCNF (encPair encNat encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_varBase.comp
        ((ComputableInPolyTime.fst _ _).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  have hocc_p : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦ ThreeExactCover.occ p.1 p.2.1)
      (encPair encCNF (encPair encNat encUnary)) (encList encNat) :=
    ThreeExactCover.computableInPolyTime_occ.comp
      ((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hstep : ComputableInPolyTime
      (fun p : CNF ℕ × (ℕ × ℕ) ↦ varGadget (varBase p.1 p.2.2) (ThreeExactCover.occ p.1 p.2.1))
      (encPair encCNF (encPair encNat encUnary)) encNatSetList :=
    computableInPolyTime_varGadget.comp (hbase_bin.prod hocc_p)
  have hzip : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.zipIdx)
      encCNF (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp SAT.computableInPolyTime_distinctVars
  have hflat : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.zipIdx.flatMap fun p ↦
        varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1))
      encCNF encNatSetList :=
    ComputableInPolyTime.flatMapWithInput hzip hstep
  have hempty : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool := by
    unfold encCNF
    fun_prop
  exact ComputableInPolyTime.ite' PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck
    (ComputableInPolyTime.ite' hempty (.const yesInstance) hflat) (.const noInstance)

/-! ### Verifier check for `NP` membership -/

private def check3Reg (x : List (List ℕ) × List (List ℕ)) : Bool :=
  (x.1.all fun S ↦ decide (x.1.count S == 1)) &&
    x.1.all ThreeExactCover.isTriple &&
    (x.1.flatten.all fun u ↦ decide (x.1.countP (fun S ↦ decide (u ∈ S)) == 3)) &&
    (x.1.flatten.all fun u ↦ decide ((x.2.filter fun S ↦ decide (u ∈ S)).length == 1))

private lemma check3Reg_iff (C l : List (List ℕ)) (hl : l.Nodup) :
    check3Reg (C, l) = true ↔
      C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
      (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
      ∀ u ∈ C.flatten, (l.toFinset.filter (u ∈ ·)).card = 1 := by
  simp only [check3Reg, Bool.and_eq_true, List.all_eq_true, ThreeExactCover.isTriple_iff,
    decide_eq_true_eq, beq_iff_eq, and_assoc]
  have hnd : (∀ S ∈ C, C.count S = 1) ↔ C.Nodup := by
    rw [List.nodup_iff_count_le_one]
    refine ⟨fun h S ↦ ?_, fun h S hS ↦ le_antisymm (h S) (List.count_pos_iff.mpr hS)⟩
    by_cases hS : S ∈ C
    · exact (h S hS).le
    · simp [List.count_eq_zero.mpr hS]
  refine and_congr hnd (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun u _ ↦ ?_)))
  rw [← List.toFinset_card_of_nodup (hl.filter fun S ↦ decide (u ∈ S)), List.toFinset_filter]
  simp

private theorem computableInPolyTime_check3Reg :
    ComputableInPolyTime check3Reg (encPair encNatSetList encNatSetList) encBool := by
  unfold check3Reg
  fun_prop

/-! ### Exact-cover properties of fixed boundary instances -/

private theorem yesInstance_mem : yesInstance ∈ ThreeExactCoverRegular := by
  refine ⟨by decide, by decide, by decide,
    {([0, 1, 2] : List ℕ), [3, 4, 5], [6, 7, 8]}, by decide, by decide⟩

private theorem noInstance_notMem : noInstance ∉ ThreeExactCoverRegular := by
  rintro ⟨-, -, -, D, hDC, hD⟩
  have hsub : D ⊆ noInstance.toFinset := fun S hS ↦ List.mem_toFinset.mpr (hDC S hS)
  have hpow : ∀ E ∈ noInstance.toFinset.powerset,
      ¬ ∀ u ∈ noInstance.flatten, (E.filter (u ∈ ·)).card = 1 := by decide
  exact hpow D (Finset.mem_powerset.mpr hsub) hD

private theorem noInstance_regular :
    noInstance.Nodup ∧ (∀ S ∈ noInstance, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ noInstance.flatten, noInstance.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ noInstance.flatten ↔ u < 6) ∧ noInstance.length = 6 := by
  refine ⟨by decide, by decide, by decide, fun u ↦ ?_, by decide⟩
  constructor
  · intro hu
    have hsub : ∀ x ∈ noInstance.flatten, x < 6 := by decide
    exact hsub u hu
  · intro hu; interval_cases u <;> decide

private theorem yesInstance_regular :
    yesInstance.Nodup ∧ (∀ S ∈ yesInstance, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ yesInstance.flatten, yesInstance.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ yesInstance.flatten ↔ u < 9) ∧ yesInstance.length = 9 := by
  refine ⟨by decide, by decide, by decide, fun u ↦ ?_, by decide⟩
  constructor
  · intro hu
    have hsub : ∀ x ∈ yesInstance.flatten, x < 9 := by decide
    exact hsub u hu
  · intro hu; interval_cases u <;> decide

/-! ### Shared structural lemmas for `varBase`, `zipIdx`, and variable gadgets -/

private theorem length_occ_eq_count_vars {φ : CNF ℕ}
    (hnd : ∀ c ∈ φ, (c.map Prod.fst).Nodup) (v : ℕ) :
    (ThreeExactCover.occ φ v).length = φ.vars.count v := by
  rw [ThreeExactCover.occ, List.length_filter_range_getD φ [] (fun c ↦ decide (v ∈ c.map Prod.fst)),
    List.length_filter_eq_sum, CNF.vars, List.map_flatten, List.count_flatten, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun c hc ↦ ?_)
  by_cases hv : v ∈ c.map Prod.fst
  · simp [hv, List.count_eq_one_of_mem (hnd c hc) hv]
  · simp [hv, List.count_eq_zero.mpr hv]

private theorem sum_length_occ_eq (φ : CNF ℕ)
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    (φ.distinctVars.flatMap (ThreeExactCover.occ φ)).length = 3 * φ.length := by
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  rw [List.length_flatMap,
    List.map_congr_left fun v _ ↦ length_occ_eq_count_vars (fun c hc ↦ (hsyn.1 c hc).2) v,
    ← List.sum_toFinset _ (CNF.nodup_distinctVars φ), CNF.distinctVars_toFinset,
    List.sum_toFinset_count_eq_length, CNF.vars, List.length_map, List.length_flatten,
    List.map_congr_left fun c hc ↦ (hsyn.1 c hc).1]
  simp [List.map_const', Nat.mul_comm]

private theorem varBase_succ {φ : CNF ℕ} {idx : ℕ} (hidx : idx < φ.distinctVars.length) :
    varBase φ (idx + 1) =
      varBase φ idx + 6 * (ThreeExactCover.occ φ φ.distinctVars[idx]).length := by
  simp only [varBase, List.take_succ_eq_append_getElem hidx, List.flatMap_append,
    List.flatMap_singleton, List.length_append]
  omega

private theorem varBase_mono {φ : CNF ℕ} {i j : ℕ} (hij : i ≤ j) : varBase φ i ≤ varBase φ j := by
  simp only [varBase]
  have hpre : (φ.distinctVars.take i).IsPrefix (φ.distinctVars.take j) := by
    rw [show φ.distinctVars.take i = (φ.distinctVars.take j).take i by
      rw [List.take_take, Nat.min_eq_left hij]]
    exact List.take_prefix i _
  have hlen := (hpre.flatMap (ThreeExactCover.occ φ)).length_le
  omega

private theorem varBase_eq_total {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) :
    varBase φ φ.distinctVars.length = 21 * φ.length := by
  simp only [varBase, List.take_length, sum_length_occ_eq φ hs]
  omega

private lemma mem_zipIdx_distinctVars {φ : CNF ℕ} {p : ℕ × ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) :
    p.2 < φ.distinctVars.length ∧ φ.distinctVars[p.2]? = some p.1 ∧ p.1 ∈ φ.distinctVars := by
  rw [List.mem_zipIdx_iff_getElem?] at hp
  have hlt : p.2 < φ.distinctVars.length :=
    List.getElem?_eq_some_iff.mp hp |>.choose
  exact ⟨hlt, hp, List.mem_of_getElem? hp⟩

private lemma snd_ne_of_ne_mem_zipIdx {α : Type*} {l : List α} {p q : α × ℕ}
    (hp : p ∈ l.zipIdx) (hq : q ∈ l.zipIdx) (hne : p ≠ q) : p.2 ≠ q.2 := by
  intro heq
  rw [List.mem_zipIdx_iff_getElem?] at hp hq
  apply hne
  exact Prod.ext (Option.some.inj ((heq ▸ hp).symm.trans hq)) heq

private lemma occ_gadget_hyps {φ : CNF ℕ} {p : ℕ × ℕ} (hp : p ∈ φ.distinctVars.zipIdx) :
    (ThreeExactCover.occ φ p.1).Nodup ∧
    (∀ j ∈ ThreeExactCover.occ φ p.1, 3 * j + 2 < varBase φ p.2) ∧
    varBase φ (p.2 + 1) = varBase φ p.2 + 6 * (ThreeExactCover.occ φ p.1).length := by
  rcases mem_zipIdx_distinctVars hp with ⟨hlt, hget, _⟩
  have hsucc := varBase_succ hlt
  have hget' : φ.distinctVars[p.2] = p.1 :=
    Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hget)
  rw [hget'] at hsucc
  refine ⟨ThreeExactCover.nodup_occ φ p.1, fun j hj ↦ ?_, hsucc⟩
  have := (ThreeExactCover.mem_occ.mp hj).1
  simp only [varBase]; omega

private lemma exists_varBase_interval {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    {u : ℕ} (hlo : 3 * φ.length ≤ u) (hhi : u < 21 * φ.length) :
    ∃ idx < φ.distinctVars.length, varBase φ idx ≤ u ∧ u < varBase φ (idx + 1) := by
  have h0 : varBase φ 0 = 3 * φ.length := by simp [varBase]
  have htot : varBase φ φ.distinctVars.length = 21 * φ.length := varBase_eq_total hs
  have aux : ∀ n ≤ φ.distinctVars.length, varBase φ 0 ≤ u → u < varBase φ n →
      ∃ idx < n, varBase φ idx ≤ u ∧ u < varBase φ (idx + 1) := by
    intro n
    induction n with
    | zero => intro _ h1 h2; omega
    | succ k ih =>
      intro hk h1 h2
      by_cases hku : varBase φ k ≤ u
      · exact ⟨k, Nat.lt_succ_self k, hku, h2⟩
      · obtain ⟨idx, hidx, hlo', hhi'⟩ := ih (by omega) h1 (by omega)
        exact ⟨idx, hidx.trans (Nat.lt_succ_self k), hlo', hhi'⟩
  exact aux φ.distinctVars.length le_rfl (by omega) (by omega)

private lemma mem_varGadget_bounds {φ : CNF ℕ} {p : ℕ × ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) {S : List ℕ}
    (hS : S ∈ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)) {z : ℕ} (hz : z ∈ S) :
    z < 3 * φ.length ∨ (varBase φ p.2 ≤ z ∧ z < varBase φ (p.2 + 1)) := by
  obtain ⟨_, _, hsucc⟩ := occ_gadget_hyps hp
  rcases mem_flatten_varGadget (List.mem_flatten.mpr ⟨S, hS, hz⟩) with ⟨j, hj, c, hc, rfl⟩ | h
  · exact Or.inl (by have := (ThreeExactCover.mem_occ.mp hj).1; omega)
  · exact Or.inr ⟨h.1, hsucc ▸ h.2⟩

private lemma disjoint_varGadget {φ : CNF ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) (hq : q ∈ φ.distinctVars.zipIdx) (hpq : p ≠ q)
    {S : List ℕ} (hSp : S ∈ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)) :
    S ∉ varGadget (varBase φ q.2) (ThreeExactCover.occ φ q.1) := by
  intro hSq
  obtain ⟨_, hlt_p, _⟩ := occ_gadget_hyps hp
  have hne_idx : p.2 ≠ q.2 := snd_ne_of_ne_mem_zipIdx hp hq hpq
  rcases List.length_eq_three.mp (isTriple_of_mem_varGadget hlt_p hSp).1 with ⟨x0, x1, x2, rfl⟩
  have hge_x1 : 3 * φ.length ≤ x1 :=
    (show 3 * φ.length ≤ varBase φ p.2 by simp [varBase]).trans (second_ge_of_mem_varGadget hSp)
  have hp_int := (mem_varGadget_bounds hp hSp (z := x1) (by simp)).resolve_left (by omega)
  have hq_int := (mem_varGadget_bounds hq hSq (z := x1) (by simp)).resolve_left (by omega)
  rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
  · have := varBase_mono (φ := φ) (show p.2 + 1 ≤ q.2 by omega); omega
  · have := varBase_mono (φ := φ) (show q.2 + 1 ≤ p.2 by omega); omega

private lemma countP_varGadget_other_eq_zero {φ : CNF ℕ} {p q : ℕ × ℕ} {u : ℕ}
    (hp : p ∈ φ.distinctVars.zipIdx) (hq : q ∈ φ.distinctVars.zipIdx) (hne : q ≠ p)
    (hlo : varBase φ p.2 ≤ u) (hhi : u < varBase φ (p.2 + 1)) :
    (varGadget (varBase φ q.2) (ThreeExactCover.occ φ q.1)).countP
      (fun S ↦ decide (u ∈ S)) = 0 := by
  obtain ⟨_, hlt_q, hsucc_q⟩ := occ_gadget_hyps hq
  have hne_i : q.2 ≠ p.2 := snd_ne_of_ne_mem_zipIdx hq hp hne
  rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
  · exact countP_varGadget_ge hlt_q
      (by rw [← hsucc_q]; exact (varBase_mono (Nat.succ_le_of_lt hlt)).trans hlo)
  · refine countP_varGadget_lt (hhi.trans_le (varBase_mono (Nat.succ_le_of_lt hgt)))
      fun j hj c hc ↦ ?_
    have := (ThreeExactCover.mem_occ.mp hj).1
    have : 3 * φ.length ≤ varBase φ p.2 := by simp [varBase]
    omega

private lemma sum_map_zipIdx_eq_single {α : Type*} {l : List α}
    {f : α × ℕ → ℕ} {p : α × ℕ} (hp : p ∈ l.zipIdx)
    (hother : ∀ q ∈ l.zipIdx, q ≠ p → f q = 0) :
    (l.zipIdx.map f).sum = f p := by
  classical
  have hnd : l.zipIdx.Nodup := List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd _)
  rw [← List.sum_toFinset _ hnd, Finset.sum_eq_single p]
  · intro q hq hne; exact hother q (List.mem_toFinset.mp hq) hne
  · intro hnot; exact absurd (List.mem_toFinset.mpr hp) hnot

private lemma length_filter_distinctVars_occ {φ : CNF ℕ} {j : ℕ} (hj : j < φ.length)
    (hcl : (φ[j].map Prod.fst).Nodup) (P : ℕ → Bool) :
    (φ.distinctVars.filter fun v ↦ decide (j ∈ ThreeExactCover.occ φ v) && P v).length =
      (φ[j].map Prod.fst).countP P := by
  have hnd1 := (CNF.nodup_distinctVars φ).filter
    fun v ↦ decide (j ∈ ThreeExactCover.occ φ v) && P v
  have hnd2 := hcl.filter P
  have hmem : ∀ v, v ∈ (φ.distinctVars.filter fun v ↦
        decide (j ∈ ThreeExactCover.occ φ v) && P v) ↔ v ∈ (φ[j].map Prod.fst).filter P := by
    intro v
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, CNF.mem_distinctVars,
      ThreeExactCover.mem_occ, hj, true_and, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem, Option.getD_some]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
    rw [CNF.vars, List.mem_map]
    rcases List.mem_map.mp h1 with ⟨l, hl, rfl⟩
    exact ⟨l, List.mem_flatten.mpr ⟨φ[j], List.getElem_mem hj, hl⟩, rfl⟩
  rw [← List.toFinset_card_of_nodup hnd1,
    show (φ.distinctVars.filter fun v ↦ decide (j ∈ ThreeExactCover.occ φ v) && P v).toFinset =
      ((φ[j].map Prod.fst).filter P).toFinset from by
        ext v; simp only [List.mem_toFinset]; exact hmem v,
    List.toFinset_card_of_nodup hnd2, ← List.countP_eq_length_filter]

/-! ### Structural invariants & exact-cover equivalence for `reduce3Reg` -/

/-- Structural regularity of `reduce3Reg φ` for every syntactically valid nonempty formula `φ`:
`C.Nodup`, `3`-uniform, `3`-regular, contiguous universe `0, …, 21 * φ.length - 1`, and
`C.length = 21 * φ.length`. -/
theorem reduce3Reg_regular {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (hne : φ.isEmpty = false) :
    let C := reduce3Reg φ
    C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ C.flatten ↔ u < 21 * φ.length) ∧ C.length = 21 * φ.length := by
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  have hC : reduce3Reg φ = φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) := by
    simp [reduce3Reg, hs, hne]
  rw [hC]
  set L := φ.distinctVars.zipIdx
  let Gf := fun p : ℕ × ℕ ↦ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  have hlen : (L.flatMap Gf).length = 21 * φ.length := by
    rw [List.length_flatMap]
    have hmap : L.map (fun p ↦ (Gf p).length) =
        φ.distinctVars.map (fun v ↦ 7 * (ThreeExactCover.occ φ v).length) := by
      have h1 : L.map (fun p ↦ (Gf p).length) =
          L.map (fun p ↦ 7 * (ThreeExactCover.occ φ p.1).length) :=
        List.map_congr_left fun p _ ↦ length_varGadget _ _
      rw [h1, show (fun p : ℕ × ℕ ↦ 7 * (ThreeExactCover.occ φ p.1).length) =
          (fun v ↦ 7 * (ThreeExactCover.occ φ v).length) ∘ Prod.fst from rfl,
        ← List.map_map, List.zipIdx_map_fst 0]
    rw [hmap, List.sum_map_mul_left, ← List.length_flatMap, sum_length_occ_eq φ hs]; omega
  have hnodup : (L.flatMap Gf).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p hp ↦ nodup_varGadget (occ_gadget_hyps hp).2.1, ?_⟩
    exact (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd _)).imp_of_mem
      fun hp hq hpq S hSp ↦ disjoint_varGadget hp hq hpq hSp
  have h3unif : ∀ S ∈ L.flatMap Gf, S.length = 3 ∧ S.Nodup := fun S hS ↦ by
    rcases List.mem_flatMap.mp hS with ⟨p, hp, hSp⟩
    exact isTriple_of_mem_varGadget (occ_gadget_hyps hp).2.1 hSp
  have hmem_flat : ∀ u, u ∈ (L.flatMap Gf).flatten ↔ u < 21 * φ.length := fun u ↦ by
    constructor
    · intro hu
      rcases List.mem_flatten.mp hu with ⟨S, hS, huS⟩
      rcases List.mem_flatMap.mp hS with ⟨p, hp, hSp⟩
      rcases mem_varGadget_bounds hp hSp huS with h | h
      · omega
      · exact h.2.trans_le
          ((varBase_mono (Nat.succ_le_of_lt (mem_zipIdx_distinctVars hp).1)).trans_eq
            (varBase_eq_total hs))
    · intro hu
      by_cases hlt3 : u < 3 * φ.length
      · have hj : u / 3 < φ.length := by omega
        have hcl := hsyn.1 φ[u / 3] (List.getElem_mem hj)
        obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (l := φ[u / 3]) (by omega)
        have hv_d : l.1 ∈ φ.distinctVars := CNF.mem_distinctVars.mpr (by
          rw [CNF.vars, List.mem_map]
          exact ⟨l, List.mem_flatten.mpr ⟨φ[u / 3], List.getElem_mem hj, hl⟩, rfl⟩)
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hv_d
        have hp_L : (l.1, idx) ∈ L := List.mem_zipIdx_iff_getElem?.mpr
          (by simp [List.getElem?_eq_getElem hidx, hget])
        have hocc_j : u / 3 ∈ ThreeExactCover.occ φ l.1 := ThreeExactCover.mem_occ.mpr
          ⟨hj, List.mem_map.mpr ⟨l, by simpa [List.getD_eq_getElem?_getD, hj] using hl, rfl⟩⟩
        obtain ⟨hnd, hlt_b, _⟩ := occ_gadget_hyps hp_L
        dsimp only at hnd hlt_b
        have hcnt := countP_varGadget_clause hnd hlt_b hocc_j (c := u % 3) (by omega)
        obtain ⟨S, hSp, huS⟩ := List.countP_pos_iff.mp
          (show 0 < (Gf (l.1, idx)).countP (fun S ↦ decide (3 * (u / 3) + u % 3 ∈ S))
            by dsimp only [Gf]; omega)
        rw [show 3 * (u / 3) + u % 3 = u by omega] at huS
        exact List.mem_flatten.mpr ⟨S, List.mem_flatMap.mpr ⟨(l.1, idx), hp_L, hSp⟩,
          of_decide_eq_true huS⟩
      · obtain ⟨idx, hidx, hlo, hhi⟩ := exists_varBase_interval hs (by omega) hu
        set v := φ.distinctVars[idx]
        have hp_L : (v, idx) ∈ L := List.mem_zipIdx_iff_getElem?.mpr
          (by simp [List.getElem?_eq_getElem hidx, v])
        obtain ⟨_, hlt_b, hsucc⟩ := occ_gadget_hyps hp_L
        dsimp only at hlt_b hsucc
        have hcnt := countP_varGadget_internal hlt_b (t := u - varBase φ idx) (by omega)
        obtain ⟨S, hSp, huS⟩ := List.countP_pos_iff.mp
          (show 0 < (Gf (v, idx)).countP (fun S ↦ decide (varBase φ idx + (u - varBase φ idx) ∈ S))
            by dsimp only [Gf]; omega)
        rw [Nat.add_sub_cancel' hlo] at huS
        exact List.mem_flatten.mpr ⟨S, List.mem_flatMap.mpr ⟨(v, idx), hp_L, hSp⟩,
          of_decide_eq_true huS⟩
  have h3reg : ∀ u ∈ (L.flatMap Gf).flatten,
      (L.flatMap Gf).countP (fun S ↦ decide (u ∈ S)) = 3 := by
    intro u hu
    have hlt21 : u < 21 * φ.length := (hmem_flat u).mp hu
    rw [List.countP_flatMap]
    simp only [Function.comp_def]
    by_cases hlt3 : u < 3 * φ.length
    · have hj : u / 3 < φ.length := by omega
      have hcl := hsyn.1 φ[u / 3] (List.getElem_mem hj)
      have h1 : L.map (fun p ↦ (Gf p).countP (fun S ↦ decide (u ∈ S))) =
          L.map (fun p ↦ if decide (u / 3 ∈ ThreeExactCover.occ φ p.1) = true then 1 else 0) := by
        refine List.map_congr_left fun p hp ↦ ?_
        obtain ⟨hnd, hlt_b, _⟩ := occ_gadget_hyps hp
        simp only [decide_eq_true_eq]
        split_ifs with hocc
        · simpa [show 3 * (u / 3) + u % 3 = u by omega] using
            countP_varGadget_clause hnd hlt_b hocc (c := u % 3) (by omega)
        · refine countP_varGadget_lt (by simp [varBase]; omega) fun j hj' c hc heq ↦ ?_
          exact hocc ((show j = u / 3 by omega) ▸ hj')
      rw [h1, show (fun p : ℕ × ℕ ↦
            if decide (u / 3 ∈ ThreeExactCover.occ φ p.1) = true then 1 else 0) =
          (fun v ↦ if decide (u / 3 ∈ ThreeExactCover.occ φ v) = true then 1 else 0) ∘ Prod.fst
          from rfl,
        ← List.map_map, List.zipIdx_map_fst 0, ← List.length_filter_eq_sum]
      simpa using (length_filter_distinctVars_occ hj hcl.2 (fun _ ↦ true)).trans
        (by simp [hcl.1])
    · obtain ⟨idx, hidx, hlo, hhi⟩ := exists_varBase_interval hs (by omega) hlt21
      set v := φ.distinctVars[idx]
      have hp_L : (v, idx) ∈ L := List.mem_zipIdx_iff_getElem?.mpr
        (by simp [List.getElem?_eq_getElem hidx, v])
      rw [sum_map_zipIdx_eq_single hp_L fun q hq hne_q ↦
        countP_varGadget_other_eq_zero hp_L hq hne_q hlo hhi]
      obtain ⟨_, hlt_b, hsucc⟩ := occ_gadget_hyps hp_L
      dsimp only at hlt_b hsucc
      have hcnt := countP_varGadget_internal hlt_b (t := u - varBase φ idx) (by omega)
      rwa [Nat.add_sub_cancel' hlo] at hcnt
  exact ⟨hnodup, h3unif, h3reg, hmem_flat, hlen⟩

/-- Forward soundness: if `reduce3Reg φ ∈ ThreeExactCoverRegular` for syntactically valid `φ`,
then `φ.OneSatisfiable`. -/
private theorem oneSatisfiable_of_mem {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h : reduce3Reg φ ∈ ThreeExactCoverRegular) : φ.OneSatisfiable := by
  by_cases hne : φ.isEmpty = true
  · have hnil := List.isEmpty_iff.mp hne
    subst hnil
    exact ⟨fun _ ↦ false, by simp [CNF.evalOne]⟩
  have hne' : φ.isEmpty = false := Bool.eq_false_iff.mpr hne
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  have hC : reduce3Reg φ = φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) := by
    simp [reduce3Reg, hs, hne']
  rcases h with ⟨_, _, _, D, hDC, hD⟩
  obtain ⟨_, _, _, hflat, _⟩ := reduce3Reg_regular hs hne'
  rw [hC] at hDC hD hflat
  set L := φ.distinctVars.zipIdx
  let Gf := fun p : ℕ × ℕ ↦ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  have hforce : ∀ p ∈ L,
      (∀ j ∈ ThreeExactCover.occ φ p.1, ∀ c < 3,
        ((D.filter fun S ↦ S ∈ Gf p).filter (3 * j + c ∈ ·)).card = 1) ∨
      (∀ j ∈ ThreeExactCover.occ φ p.1, ∀ c < 3,
        ((D.filter fun S ↦ S ∈ Gf p).filter (3 * j + c ∈ ·)).card = 0) := by
    intro p hp
    obtain ⟨hnd, hlt_b, hsucc⟩ := occ_gadget_hyps hp
    refine varGadget_forcing hnd hlt_b fun t ht ↦ ?_
    have hlt_p := (mem_zipIdx_distinctVars hp).1
    have hu_lt : varBase φ p.2 + t < 21 * φ.length := by
      have := (varBase_mono (φ := φ) (show p.2 + 1 ≤ φ.distinctVars.length by omega)).trans_eq
        (varBase_eq_total hs)
      omega
    have hEq : (D.filter fun S ↦ S ∈ Gf p).filter (varBase φ p.2 + t ∈ ·) =
        D.filter (varBase φ p.2 + t ∈ ·) := by
      ext S
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨hSD, _⟩, huS⟩ ↦ ⟨hSD, huS⟩, fun ⟨hSD, huS⟩ ↦ ⟨⟨hSD, ?_⟩, huS⟩⟩
      rcases List.mem_flatMap.mp (hDC S hSD) with ⟨q, hq, hSq⟩
      by_cases hqp : q = p
      · exact hqp ▸ hSq
      · exfalso
        have h0 := countP_varGadget_other_eq_zero hp hq hqp (u := varBase φ p.2 + t)
          (by omega) (by omega)
        exact (by simpa [huS] using List.countP_eq_zero.mp h0 S hSq : False)
    rw [hEq]
    exact hD _ ((hflat _).mpr hu_lt)
  let τ : ℕ → Bool := fun v ↦
    if v ∈ φ.distinctVars then
      decide (∀ j ∈ ThreeExactCover.occ φ v,
        ((D.filter fun S ↦ S ∈ Gf (v, φ.distinctVars.idxOf v)).filter (3 * j ∈ ·)).card = 1)
    else false
  refine ⟨τ, ?_⟩
  rw [CNF.evalOne, List.all_eq_true]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [Clause.evalOne, beq_iff_eq]
  have hcl := hsyn.1 φ[j] (List.getElem_mem hj)
  have hpos_cl := (OneSAT.positiveCheck_iff φ).mp hsyn.2.1 φ[j] (List.getElem_mem hj)
  have hD_j := hD (3 * j) ((hflat (3 * j)).mpr (by omega))
  have hpart : ∀ v ∈ φ[j].map Prod.fst, (v, φ.distinctVars.idxOf v) ∈ L := fun v hv ↦ by
    have hv_d : v ∈ φ.distinctVars := CNF.mem_distinctVars.mpr (by
      rw [CNF.vars, List.mem_map]
      rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
      exact ⟨l, List.mem_flatten.mpr ⟨φ[j], List.getElem_mem hj, hl⟩, rfl⟩)
    have hidx := List.idxOf_lt_length_iff.mpr hv_d
    exact List.mem_zipIdx_iff_getElem?.mpr
      (by rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf])
  have hsum_eq : (D.filter (3 * j ∈ ·)).card =
      ∑ v ∈ (φ[j].map Prod.fst).toFinset,
        ((D.filter fun S ↦ S ∈ Gf (v, φ.distinctVars.idxOf v)).filter (3 * j ∈ ·)).card := by
    have hbi : D.filter (3 * j ∈ ·) =
        ((φ[j].map Prod.fst).toFinset).biUnion fun v ↦
          (D.filter fun S ↦ S ∈ Gf (v, φ.distinctVars.idxOf v)).filter (3 * j ∈ ·) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset]
      refine ⟨fun ⟨hSD, hjS⟩ ↦ ?_, fun ⟨_, _, ⟨hSD, _⟩, hjS⟩ ↦ ⟨hSD, hjS⟩⟩
      rcases List.mem_flatMap.mp (hDC S hSD) with ⟨p, hp, hSp⟩
      rcases mem_zipIdx_distinctVars hp with ⟨hlt, hget, _⟩
      have hidx_eq : φ.distinctVars.idxOf p.1 = p.2 := by
        have hget' : φ.distinctVars[p.2] = p.1 :=
          Option.some.inj (by rwa [List.getElem?_eq_getElem hlt] at hget)
        rw [← hget', (CNF.nodup_distinctVars φ).idxOf_getElem p.2 hlt]
      have hj_occ : j ∈ ThreeExactCover.occ φ p.1 := by
        by_contra hnot
        have h0 := countP_varGadget_lt (base := varBase φ p.2) (O := ThreeExactCover.occ φ p.1)
          (u := 3 * j) (by simp [varBase]; omega)
          fun j' hj' c hc heq ↦ hnot ((show j' = j by omega) ▸ hj')
        exact (by simpa [hjS] using List.countP_eq_zero.mp h0 S hSp : False)
      exact ⟨p.1, by simpa [ThreeExactCover.mem_occ, hj, List.getD_eq_getElem?_getD] using hj_occ,
        ⟨hSD, hidx_eq ▸ hSp⟩, hjS⟩
    rw [hbi, Finset.card_biUnion]
    intro v1 hv1 v2 hv2 hne_v
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS1 hS2
    exact disjoint_varGadget (hpart v1 (List.mem_toFinset.mp hv1))
      (hpart v2 (List.mem_toFinset.mp hv2)) (fun heq ↦ hne_v (congrArg Prod.fst heq))
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS1).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hS2).1).2
  have hcount_eq : φ[j].countP (Literal.eval τ) =
      ∑ v ∈ (φ[j].map Prod.fst).toFinset,
        ((D.filter fun S ↦ S ∈ Gf (v, φ.distinctVars.idxOf v)).filter (3 * j ∈ ·)).card := by
    have h1 : φ[j].countP (Literal.eval τ) = (φ[j].map Prod.fst).countP τ := by
      rw [List.countP_map]
      exact List.countP_congr fun l hl ↦ by simp [Literal.eval, hpos_cl l hl]
    rw [h1, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hcl.2.filter _),
      List.toFinset_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_cl := List.mem_toFinset.mp hv
    have hp_L := hpart v hv_cl
    have hv_d := (mem_zipIdx_distinctVars hp_L).2.2
    have hj_occ : j ∈ ThreeExactCover.occ φ v :=
      ThreeExactCover.mem_occ.mpr (by simpa [hj, List.getD_eq_getElem?_getD] using hv_cl)
    rcases hforce _ hp_L with hT | hF
    · have hτ : τ v = true := by
        simp only [τ, hv_d, ↓reduceIte, decide_eq_true_eq]
        intro j' hj'; exact hT j' hj' 0 (by omega)
      simpa [hτ] using (hT j hj_occ 0 (by omega)).symm
    · have hF0 := hF j hj_occ 0 (by omega)
      simp only [add_zero] at hF0
      have hτ : τ v = false := by
        simp only [τ, hv_d, ↓reduceIte, decide_eq_false_iff_not]
        intro h; have := h j hj_occ; omega
      simpa [hτ] using hF0.symm
  rw [hcount_eq, ← hsum_eq, hD_j]

/-- Reverse soundness: if `φ` is syntactically valid and `φ.OneSatisfiable`, then
`reduce3Reg φ ∈ ThreeExactCoverRegular`. -/
private theorem mem_of_oneSatisfiable {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h : φ.OneSatisfiable) : reduce3Reg φ ∈ ThreeExactCoverRegular := by
  by_cases hne : φ.isEmpty = true
  · simpa [reduce3Reg, hs, hne] using yesInstance_mem
  have hne' : φ.isEmpty = false := Bool.eq_false_iff.mpr hne
  have hsyn := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).mp hs
  obtain ⟨hndC, h3uC, h3rC, hflatC, _⟩ := reduce3Reg_regular hs hne'
  have hC : reduce3Reg φ = φ.distinctVars.zipIdx.flatMap fun p ↦
      varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) := by
    simp [reduce3Reg, hs, hne']
  rcases h with ⟨τ, hτ⟩
  set L := φ.distinctVars.zipIdx
  let Gf := fun p : ℕ × ℕ ↦ varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  let Df := fun p : ℕ × ℕ ↦
    if τ p.1 then gadgetTrue (varBase φ p.2) (ThreeExactCover.occ φ p.1)
    else gadgetFalse (varBase φ p.2) (ThreeExactCover.occ φ p.1)
  let DList := L.flatMap Df
  have hDf_sub : ∀ p ∈ L, ∀ S ∈ Df p, S ∈ Gf p := fun p _ S hSp ↦ by
    dsimp [Df] at hSp; split_ifs at hSp
    · exact gadgetTrue_subset hSp
    · exact gadgetFalse_subset hSp
  have hD_sub : ∀ S ∈ DList, S ∈ reduce3Reg φ := fun S hS ↦ by
    rw [hC]; rcases List.mem_flatMap.mp hS with ⟨p, hp, hSp⟩
    exact List.mem_flatMap.mpr ⟨p, hp, hDf_sub p hp S hSp⟩
  have hD_nd : DList.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ ↦ by
      dsimp [Df]; split_ifs; exacts [nodup_gadgetTrue _ _, nodup_gadgetFalse _ _], ?_⟩
    have hndC' := hndC
    rw [hC, List.nodup_flatMap] at hndC'
    exact hndC'.2.imp_of_mem fun hp hq hdisj S hSp hSq ↦
      hdisj (hDf_sub _ hp S hSp) (hDf_sub _ hq S hSq)
  refine ⟨hndC, h3uC, h3rC, DList.toFinset,
    fun S hS ↦ hD_sub S (List.mem_toFinset.mp hS), fun u hu ↦ ?_⟩
  have hfilt : DList.toFinset.filter (u ∈ ·) = (DList.filter fun S ↦ decide (u ∈ S)).toFinset := by
    ext S; simp
  rw [hfilt, List.toFinset_card_of_nodup (hD_nd.filter _),
    ← List.countP_eq_length_filter, List.countP_flatMap]
  simp only [Function.comp_def]
  have hlt21 : u < 21 * φ.length := (hflatC u).mp hu
  by_cases hlt3 : u < 3 * φ.length
  · have hj : u / 3 < φ.length := by omega
    have hcl := hsyn.1 φ[u / 3] (List.getElem_mem hj)
    have hpos_cl := (OneSAT.positiveCheck_iff φ).mp hsyn.2.1 φ[u / 3] (List.getElem_mem hj)
    have heval : φ[u / 3].countP (Literal.eval τ) = 1 := by
      rw [CNF.evalOne, List.all_eq_true] at hτ
      simpa [Clause.evalOne] using hτ φ[u / 3] (List.getElem_mem hj)
    have h1 : L.map (fun p ↦ (Df p).countP (fun S ↦ decide (u ∈ S))) =
        L.map (fun p ↦ if decide (u / 3 ∈ ThreeExactCover.occ φ p.1) && τ p.1 then 1 else 0) := by
      refine List.map_congr_left fun p hp ↦ ?_
      obtain ⟨hnd, hlt_b, _⟩ := occ_gadget_hyps hp
      dsimp [Df]
      by_cases hτp : τ p.1 = true
      · simp only [hτp, ↓reduceIte, Bool.and_true, decide_eq_true_eq]
        split_ifs with hcond
        · simpa [show 3 * (u / 3) + u % 3 = u by omega] using
            countP_gadgetTrue_clause hnd hlt_b hcond (c := u % 3) (by omega)
        · refine countP_gadgetTrue_lt (by simp [varBase]; omega) fun j hj' c hc heq ↦ ?_
          exact hcond ((show j = u / 3 by omega) ▸ hj')
      · have hτf : τ p.1 = false := Bool.eq_false_iff.mpr hτp
        simp only [hτf, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        exact countP_gadgetFalse_lt (by simp [varBase]; omega)
    rw [h1, show (fun p : ℕ × ℕ ↦
          if decide (u / 3 ∈ ThreeExactCover.occ φ p.1) && τ p.1 then 1 else 0) =
        (fun v ↦ if decide (u / 3 ∈ ThreeExactCover.occ φ v) && τ v then 1 else 0) ∘ Prod.fst
        from rfl,
      ← List.map_map, List.zipIdx_map_fst 0, ← List.length_filter_eq_sum,
      length_filter_distinctVars_occ hj hcl.2 τ]
    have hcl_eq : (φ[u / 3].map Prod.fst).countP τ = φ[u / 3].countP (Literal.eval τ) := by
      rw [List.countP_map]
      exact List.countP_congr fun l hl ↦ by simp [Literal.eval, hpos_cl l hl]
    rw [hcl_eq, heval]
  · obtain ⟨idx, hidx, hlo, hhi⟩ := exists_varBase_interval hs (by omega) hlt21
    set v := φ.distinctVars[idx]
    have hp_L : (v, idx) ∈ L := List.mem_zipIdx_iff_getElem?.mpr
      (by simp [List.getElem?_eq_getElem hidx, v])
    rw [sum_map_zipIdx_eq_single hp_L]
    · obtain ⟨_, hlt_b, hsucc⟩ := occ_gadget_hyps hp_L
      dsimp only at hlt_b hsucc
      dsimp [Df]; split_ifs
      · have hcnt := countP_gadgetTrue_internal hlt_b (t := u - varBase φ idx) (by omega)
        rwa [Nat.add_sub_cancel' hlo] at hcnt
      · have hcnt := countP_gadgetFalse_internal (base := varBase φ idx)
          (O := ThreeExactCover.occ φ v) (t := u - varBase φ idx) (by omega)
        rwa [Nat.add_sub_cancel' hlo] at hcnt
    · intro q hq hne_q
      have h0 := countP_varGadget_other_eq_zero hp_L hq hne_q hlo hhi
      exact List.countP_eq_zero.mpr fun S hS ↦ List.countP_eq_zero.mp h0 S (hDf_sub q hq S hS)

/-- Exact correctness of `reduce3Reg`: `reduce3Reg φ ∈ ThreeExactCoverRegular ↔
φ ∈ PositiveOneInExactThreeSATThree`. -/
theorem reduce3Reg_mem_iff (φ : CNF ℕ) :
    reduce3Reg φ ∈ ThreeExactCoverRegular ↔ φ ∈ PositiveOneInExactThreeSATThree := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · exact ⟨fun h ↦ ⟨hs, oneSatisfiable_of_mem hs h⟩, fun h ↦ mem_of_oneSatisfiable hs h.2⟩
  · simpa [reduce3Reg, hs] using noInstance_notMem

/-- Structural regularity for ALL outputs of `reduce3Reg φ`: `3`-uniform, `3`-regular, contiguous
universe `[0, n')`, `m' = n'`, and `3 ∣ n'` with `n' ≥ 6`. -/
theorem reduce3Reg_always_regular (φ : CNF ℕ) :
    let C := reduce3Reg φ
    C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
    (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
    (∀ u, u ∈ C.flatten ↔ u < C.length) ∧ 3 ∣ C.length ∧ 6 ≤ C.length := by
  unfold reduce3Reg
  split_ifs with hs hne
  · rcases yesInstance_regular with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun u ↦ by rw [h5]; exact h4 u, by omega, by omega⟩
  · have hne' : φ.isEmpty = false := Bool.eq_false_iff.mpr hne
    obtain ⟨h1, h2, h3, h4, h5⟩ := reduce3Reg_regular hs hne'
    have hC : reduce3Reg φ = φ.distinctVars.zipIdx.flatMap fun p ↦
        varGadget (varBase φ p.2) (ThreeExactCover.occ φ p.1) := by
      simp [reduce3Reg, hs, hne']
    rw [hC] at h1 h2 h3 h4 h5
    have hpos : 1 ≤ φ.length := by
      cases φ with
      | nil => simp at hne
      | cons _ _ => simp
    exact ⟨h1, h2, h3, fun u ↦ by rw [h5]; exact h4 u, ⟨7 * φ.length, by omega⟩, by omega⟩
  · rcases noInstance_regular with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun u ↦ by rw [h5]; exact h4 u, by omega, by omega⟩

end ThreeExactCoverRegular

open ThreeExactCoverRegular in
/-- `ThreeExactCoverRegular` belongs to `NP`. -/
theorem ThreeExactCoverRegular_mem_NP : ThreeExactCoverRegular ∈ NP encNatSetList := by
  convert mem_NP_of_subsetWitness (enc := encNatSetList) (encγ := encList encNat)
    (vs := fun C ↦ C) (check := check3Reg)
    (P := fun C D ↦ C.Nodup ∧ (∀ S ∈ C, S.length = 3 ∧ S.Nodup) ∧
      (∀ u ∈ C.flatten, C.countP (fun S ↦ decide (u ∈ S)) = 3) ∧
      ∀ u ∈ C.flatten, (D.filter (u ∈ ·)).card = 1)
    (by fun_prop) computableInPolyTime_check3Reg (fun C l hl _ ↦ check3Reg_iff C l hl) using 1
  ext C
  simp only [ThreeExactCoverRegular, IsExactCover, Set.mem_ofPred_eq]
  tauto

/-- `PositiveOneInExactThreeSATThree` reduces in polynomial time to `ThreeExactCoverRegular`. -/
theorem polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeExactCoverRegular :
    PolyTimeReducible encCNF encNatSetList
      PositiveOneInExactThreeSATThree ThreeExactCoverRegular :=
  ⟨ThreeExactCoverRegular.reduce3Reg, ThreeExactCoverRegular.computableInPolyTime_reduce3Reg,
    fun φ ↦ (ThreeExactCoverRegular.reduce3Reg_mem_iff φ).symm⟩

/-- `ThreeExactCoverRegular` is `NP`-hard. -/
theorem ThreeExactCoverRegular_npHard : NPHard encNatSetList ThreeExactCoverRegular :=
  PositiveOneInExactThreeSATThree_npHard.trans
    polyTimeReducible_PositiveOneInExactThreeSATThree_ThreeExactCoverRegular

/-- **3-regular Exact Cover by 3-sets (`3XC-3`) is `NP`-complete.** -/
theorem ThreeExactCoverRegular_npComplete : NPComplete encNatSetList ThreeExactCoverRegular :=
  ⟨ThreeExactCoverRegular_mem_NP, ThreeExactCoverRegular_npHard⟩

end Cslib.Complexity
