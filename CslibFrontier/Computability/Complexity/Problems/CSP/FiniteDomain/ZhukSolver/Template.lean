/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Defs
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Deficit
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.FourTypes
public import CslibFrontier.Logics.Polymorphism.Rectangularity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.ListsUpTo
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Precomputed Finite Template Tables and Scope Deduplication

Internal template-table construction and scope-deduplication module for the finite-domain CSP Zhuk
solver:
1. `ValidTemplateTables`: semantic specification of the finite lookup tables `TemplateTables` for
   fixed template constants `(d, r_max, w)` covering `Subgen_w`, Zhuk's Four-Type classification
   (binary absorbing/central, polynomially complete quotient class, and minimal prime-linear
   quotient coordinates), bounded-arity critical decompositions, and unique strict covers.
2. `exists_validTemplateTables`: non-constructive existence of valid finite lookup tables via
   `Classical.choose` using `zhuk_four_types_of_specialWNU`, `minLinearCong_spec`,
   `IdemAlg.prime_dvd_sub_one_of_nonzero_wnuSum`, `exists_inter_isCriticalRel_of_isSubdirectPi`, and
   `IsMeetIrredSubalg.uniqueCover_spec`.
3. `dedupScopeCSP_spec` & `computableInPolyTime_dedupScopeCSP`: exact semantics and polynomial-time
   certificate for once-at-entry scope deduplication.
4. `defectCard_eq_miss` & `isAllFull_eq_true_iff`: equivalence between executable `defectCard` /
   `isAllFull` and semantic `Deficit.miss` / `Deficit.Bound d 0`.

## Main definitions

* `Cslib.Complexity.FinCSP.ZhukSolver.ValidTemplateTables`: semantic contract for precomputed
  finite template lookup tables.
* `Cslib.Complexity.FinCSP.ZhukSolver.domListSet`: `Set (Fin d)` denoted by a domain list.

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.exists_validTemplateTables`
* `Cslib.Complexity.FinCSP.ZhukSolver.dedupScopeCSP_spec`,
  `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_dedupScopeCSP`
* `Cslib.Complexity.FinCSP.ZhukSolver.defectCard_eq_miss`,
  `Cslib.Complexity.FinCSP.ZhukSolver.isAllFull_eq_true_iff`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.Logic Cslib.Logic.Polymorphism Turing.MultiTapeTM

public section

/-! ### Semantic domain sets and `ValidTemplateTables` contract -/

/-- Subset of `Fin d` represented by a domain list `dom : List ℕ`. -/
@[expose] def domListSet (d : ℕ) (dom : List ℕ) : Set (Fin d) :=
  {a | a.val ∈ dom}

/-- Membership characterization of `canonDom d l`. -/
theorem mem_canonDom {d a : ℕ} {l : List ℕ} : a ∈ canonDom d l ↔ a < d ∧ a ∈ l := by
  simp only [canonDom, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq,
    exists_eq_right]

/-- Canonicalizing a domain list preserves its denoted subset of `Fin d`. -/
theorem domListSet_canonDom (d : ℕ) (l : List ℕ) : domListSet d (canonDom d l) = domListSet d l :=
  Set.ext fun a => by simp only [domListSet, Set.mem_ofPred_eq, mem_canonDom, a.isLt, true_and]

/-- Semantic validity of precomputed finite `TemplateTables` for a fixed special-WNU polymorphism
`w : (Fin m → Fin d) → Fin d` and arity bound `r_max`. -/
structure ValidTemplateTables {d m : ℕ} [NeZero m] (r_max : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (tables : TemplateTables) : Prop where
  /-- `subgenWTable` returns the canonical domain list of `(wnuAlg m w hw_idem).Subgen P`. -/
  subgenW_spec : ∀ (P : List ℕ),
    let S := lookupSubgenW tables (canonDom d P)
    S = canonDom d S ∧
    domListSet d S = (IdemAlg.wnuAlg m w hw_idem).Subgen (domListSet d P)
  /-- `binAbsOrCenterTable` returns a proper nonempty binary-absorbing or central subalgebra for
  every nontrivial `w`-subalgebra admitting one, and `none` otherwise. -/
  binAbsOrCenter_spec : ∀ (D : List ℕ),
    let hD : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D) → Prop := fun hsub =>
      (domListSet d D).Nontrivial →
      match tables.binAbsOrCenterTable.lookup (canonDom d D) with
      | some B =>
        B = canonDom d B ∧
        (domListSet d B).Nonempty ∧
        domListSet d B ⊂ domListSet d D ∧
        let B' : Set (domListSet d D) := {a | a.val ∈ domListSet d B}
        hsub.subtypeAlg.IsBinAbsorbing B' ∨ hsub.subtypeAlg.IsCentralSubalg B'
      | none =>
        hsub.subtypeAlg.IsBinAbsFree ∧ hsub.subtypeAlg.IsCentralFree
    ∀ hsub, hD hsub
  /-- `pcClassTable` returns a proper nonempty congruence class of a polynomially complete
  quotient for every nontrivial BAF+CF `w`-subalgebra admitting one, and `none` otherwise. -/
  pcClass_spec : ∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
    (domListSet d D).Nontrivial →
    hsub.subtypeAlg.IsBinAbsFree → hsub.subtypeAlg.IsCentralFree →
    match tables.pcClassTable.lookup (canonDom d D) with
    | some C =>
      C = canonDom d C ∧
      (domListSet d C).Nonempty ∧
      domListSet d C ⊂ domListSet d D ∧
      ∃ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ)
        (a₀ : domListSet d D),
        hθ.quotAlg.IsPolynomiallyComplete ∧
        ∀ b : domListSet d D, b.val ∈ domListSet d C ↔ (a₀, b) ∈ θ
    | none =>
      ∀ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete
  /-- `linearTable` returns `none` on singleton domains and, on every nontrivial BAF+CF no-PC
  `w`-subalgebra `D`, returns the minimal prime-linear quotient coordinates inducing
  `minLinearCong_spec`. -/
  linear_spec : ∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
    ((domListSet d D).Subsingleton →
      tables.linearTable.lookup (canonDom d D) = none) ∧
    ((domListSet d D).Nontrivial →
      hsub.subtypeAlg.IsBinAbsFree → hsub.subtypeAlg.IsCentralFree →
      (∀ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) →
      ∃ coords : List (ℕ × List ℕ),
        tables.linearTable.lookup (canonDom d D) = some coords ∧
        coords ≠ [] ∧
        (∀ c ∈ coords, c.1.Prime ∧ c.1 ≤ d ∧ c.1 ∣ m - 1 ∧ c.2.length = d ∧
          ∀ v ∈ c.2, v < c.1) ∧
        let hlin := IdemAlg.isCong_minLinearCong hsub.subtypeAlg
        ∃ e : Quotient hlin.setoid ≃ ∀ j : Fin coords.length, ZMod coords[j].1,
          (∀ a : domListSet d D, ∀ j : Fin coords.length,
            (e (Quotient.mk hlin.setoid a) j).val = coords[j].2.getD a.val.val 0) ∧
          (∀ x : Fin m → Quotient hlin.setoid,
            e (hlin.quotAlg.op (IdemAlg.wnuOp m) x) = fun j => ∑ r : Fin m, e (x r) j))
  /-- `critDecompTable` decomposes every duplicate-free bounded-arity subdirect `w`-invariant
  constraint into duplicate-free well-formed critical factors whose intersection equals the
  constraint relation (and empty iff full). -/
  critDecomp_spec : ∀ (I : MultiSortedCSP), I.WellFormed d →
      ∀ (hpoly : I.HasPolymorphism d w) (c : MultiConstraint) (hc_wf : c.WellFormed d I.numVars),
      c.scope.Nodup → c.scope.length ≤ r_max → IsPolymorphism w (c.relSet d) →
      (∀ t ∈ c.relSet d, ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val]) →
      IdemAlg.IsSubdirectPi (c.domRelSet d I) →
    let cs := critDecomposeConstraint d r_max tables I.domains c
    (∀ f ∈ cs,
      f.scope.Nodup ∧ f.scope.length ≤ c.scope.length ∧ f.WellFormed d I.numVars ∧
      IsPolymorphism w (f.relSet d) ∧
      (∀ t ∈ f.relSet d, ∀ i : Fin f.scope.length, t i ∈ I.domSet d f.scope[i.val]) ∧
      (∃ idx : Fin f.scope.length → Fin c.scope.length,
        (∀ i, c.scope[(idx i).val] = f.scope[i.val]) ∧
        ∀ t : Fin c.scope.length → Fin d, t ∈ c.relSet d → t ∘ idx ∈ f.relSet d) ∧
      ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
        IdemAlg.IsCriticalRel (f.scopeAlg d I w hw_idem hpoly hfc) (f.domRelSet d I)) ∧
    (∀ σ : Fin I.numVars → Fin d, (∀ x, σ x ∈ I.domSet d x.val) →
      ((fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hc_wf.1 _ (List.getElem_mem i.isLt)⟩) ∈
        c.relSet d ↔
       ∀ f ∈ cs, ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
         (fun i : Fin f.scope.length => σ ⟨f.scope[i.val], hfc _ (List.getElem_mem i.isLt)⟩) ∈
           f.relSet d)) ∧
    (cs = [] ↔ c.domRelSet d I = Set.univ)
  /-- `uniqueCoverTable` returns the exact unique strict cover of every duplicate-free
  bounded-arity critical constraint on `I`. -/
  uniqueCover_spec : ∀ (I : MultiSortedCSP), I.WellFormed d →
      ∀ (hpoly : I.HasPolymorphism d w) (c : MultiConstraint) (hc_wf : c.WellFormed d I.numVars),
      c.scope.Nodup → c.scope.length ≤ r_max → IsPolymorphism w (c.relSet d) →
      IdemAlg.IsCriticalRel (c.scopeAlg d I w hw_idem hpoly hc_wf.1) (c.domRelSet d I) →
    let cStar := uniqueCoverConstraint d r_max tables I.domains c
    cStar.scope = c.scope ∧
    cStar.WellFormed d I.numVars ∧
    IsPolymorphism w (cStar.relSet d) ∧
    (∀ t ∈ cStar.relSet d, ∀ i : Fin cStar.scope.length, t i ∈ I.domSet d cStar.scope[i.val]) ∧
    (∀ t : Fin c.scope.length → Fin d,
      t ∈ cStar.relSet d ↔
        ∃ ht : ∀ i, t i ∈ I.domSet d c.scope[i.val],
          (fun i => ⟨t i, ht i⟩) ∈ c.uniqueCover d I w hw_idem hpoly hc_wf.1) ∧
    c.domRelSet d I ⊂ ({ cStar with scope := c.scope } : MultiConstraint).domRelSet d I

end

/-! ### Internal decomposition lemmas -/

/-- Existence of the finite `subgenWTable` for `(d, w)`. -/
theorem exists_subgenWTable {d m : ℕ} [NeZero m]
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) :
    ∃ tbl : List (List ℕ × List ℕ), ∀ P : List ℕ,
      let S := (tbl.lookup (canonDom d P)).getD (canonDom d P)
      S = canonDom d S ∧
      domListSet d S = (IdemAlg.wnuAlg m w hw_idem).Subgen (domListSet d P) := by
  classical
  let A := IdemAlg.wnuAlg m w hw_idem
  let clos (K : List ℕ) : List ℕ :=
    (List.range d).filter fun a =>
      decide (∃ h : a < d, (⟨a, h⟩ : Fin d) ∈ A.Subgen (domListSet d K))
  let tbl : List (List ℕ × List ℕ) := (List.range d).sublists.map fun K => (K, clos K)
  refine ⟨tbl, fun P => ?_⟩
  have hmem : canonDom d P ∈ (List.range d).sublists :=
    List.mem_sublists.mpr List.filter_sublist
  have hfind : tbl.lookup (canonDom d P) = some (clos (canonDom d P)) := by
    rw [Cslib.ForMathlib.List.lookup_map_prodMk, ite_eq_left hmem]
  dsimp only
  rw [hfind, Option.getD_some]
  constructor
  · symm
    apply List.filter_congr
    intro a ha
    have ha_lt : a < d := List.mem_range.mp ha
    rw [Bool.eq_iff_iff]
    simp only [clos, List.any_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq,
      beq_iff_eq]
    exact ⟨fun ⟨_, ⟨_, hq⟩, hba⟩ => hba ▸ hq, fun hq => ⟨a, ⟨ha_lt, hq⟩, rfl⟩⟩
  · have hdom : domListSet d (canonDom d P) = domListSet d P := domListSet_canonDom d P
    ext a
    simp only [domListSet, Set.mem_ofPred_eq, clos, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨_, ha⟩ := of_decide_eq_true h
      have ha' : a ∈ A.Subgen (domListSet d (canonDom d P)) := ha
      rw [hdom] at ha'
      exact ha'
    · intro ha
      have ha' : a ∈ A.Subgen (domListSet d P) := ha
      rw [← hdom] at ha'
      exact ⟨a.isLt, decide_eq_true ⟨a.isLt, ha'⟩⟩

/-- Realize any function `f : Set (Fin d) → Option β` by a finite association table keyed by
`canonDom d`. -/
theorem exists_domTable {d : ℕ} {β : Type} (f : Set (Fin d) → Option β) :
    ∃ tbl : List (List ℕ × β), ∀ D : List ℕ,
      tbl.lookup (canonDom d D) = f (domListSet d D) := by
  have hlu (keys : List (List ℕ)) (k : List ℕ) :
      (keys.filterMap fun x => (f (domListSet d x)).map (x, ·)).lookup k =
        if k ∈ keys then f (domListSet d k) else none := by
    induction keys with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.mem_cons] at ih ⊢
      by_cases hkx : k = x
      · subst hkx
        cases h : f (domListSet d k) with
        | none => simp only [Option.map_none, ih, h, true_or, ↓reduceIte, ite_self]
        | some v => simp only [Option.map_some, List.lookup_cons, beq_self_eq_true, true_or,
            ↓reduceIte]
      · cases h : f (domListSet d x) with
        | none => simp only [Option.map_none, ih, hkx, false_or]
        | some v => simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hkx,
            ih, hkx, false_or]
  refine ⟨(List.range d).sublists.filterMap fun x => (f (domListSet d x)).map (x, ·), fun D => ?_⟩
  have hmem : canonDom d D ∈ (List.range d).sublists := List.mem_sublists.mpr List.filter_sublist
  rw [hlu, ite_eq_left hmem]
  exact congrArg f (domListSet_canonDom d D)

/-- Represent any proper nonempty subset `X` of `S : Set (Fin d)` as a canonical domain list `L`
with `domListSet d L ⊂ S` matching `X` on `S`. -/
theorem exists_canonDom_of_ssubset {d : ℕ} {S : Set (Fin d)} {X : Set S}
    (hne : X.Nonempty) (hX : X ≠ Set.univ) :
    ∃ L : List ℕ, L = canonDom d L ∧ (domListSet d L).Nonempty ∧ domListSet d L ⊂ S ∧
      ∀ a : S, a.val ∈ domListSet d L ↔ a ∈ X := by
  classical
  let L : List ℕ := (List.range d).filter fun a =>
    decide (∃ (ha : a < d) (h : ⟨a, ha⟩ ∈ S), (⟨⟨a, ha⟩, h⟩ : S) ∈ X)
  have hL_set : domListSet d L = Subtype.val '' X := Set.ext fun a => by
    simp only [domListSet, L, Set.mem_ofPred_eq, List.mem_filter, List.mem_range,
      decide_eq_true_eq, a.isLt, true_and, Set.mem_image]
    exact ⟨fun ⟨_, h, hx⟩ => ⟨⟨a, h⟩, hx, rfl⟩,
      fun ⟨y, hy, hya⟩ => by
        subst hya
        exact ⟨trivial, y.property, hy⟩⟩
  refine ⟨L, List.filter_congr fun a ha => Bool.eq_iff_iff.mpr ?_,
    hL_set ▸ hne.image Subtype.val,
    hL_set ▸ Set.ssubset_iff_subset_ne.mpr ⟨Subtype.coe_image_subset S X, fun heq =>
      hX <| Set.eq_univ_of_forall fun x => by
        obtain ⟨y, hy, hyx⟩ : x.val ∈ Subtype.val '' X := heq.symm ▸ x.property
        exact Subtype.ext hyx ▸ hy⟩,
    fun a => by
      rw [hL_set]
      exact Subtype.val_injective.mem_set_image⟩
  simp only [L, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_filter, List.mem_range]
  exact ⟨fun h => ⟨a, ⟨List.mem_range.mp ha, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, hba⟩ => hba ▸ h⟩

/-- Existence of the finite `binAbsOrCenterTable` (Types 1–2) for `(d, w)`. -/
theorem exists_binAbsOrCenterTable {d m : ℕ} [NeZero m]
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) :
    ∃ tbl : List (List ℕ × List ℕ),
      ∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
        (domListSet d D).Nontrivial →
        match tbl.lookup (canonDom d D) with
        | some B =>
          B = canonDom d B ∧ (domListSet d B).Nonempty ∧ domListSet d B ⊂ domListSet d D ∧
          let B' : Set (domListSet d D) := {a | a.val ∈ domListSet d B}
          hsub.subtypeAlg.IsBinAbsorbing B' ∨ hsub.subtypeAlg.IsCentralSubalg B'
        | none => hsub.subtypeAlg.IsBinAbsFree ∧ hsub.subtypeAlg.IsCentralFree := by
  classical
  let P (S : Set (Fin d)) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg S) (B : List ℕ) : Prop :=
    B = canonDom d B ∧ (domListSet d B).Nonempty ∧ domListSet d B ⊂ S ∧
    let B' : Set S := {a | a.val ∈ domListSet d B}
    hsub.subtypeAlg.IsBinAbsorbing B' ∨ hsub.subtypeAlg.IsCentralSubalg B'
  obtain ⟨tbl, htbl⟩ := exists_domTable (d := d) fun S =>
    if h : ∃ hsub B, P S hsub B then some h.choose_spec.choose else none
  refine ⟨tbl, fun D hsub _ => ?_⟩
  rw [htbl]
  split_ifs with h
  · exact h.choose_spec.choose_spec
  · have hnot : ∀ B' : Set (domListSet d D), B'.Nonempty → B' ≠ Set.univ →
        ¬ (hsub.subtypeAlg.IsBinAbsorbing B' ∨ hsub.subtypeAlg.IsCentralSubalg B') :=
      fun B' h1 h2 h3 => by
        obtain ⟨B, hc, hne, hss, hmem⟩ := exists_canonDom_of_ssubset h1 h2
        have hBeq : {a : domListSet d D | a.val ∈ domListSet d B} = B' := Set.ext hmem
        exact h ⟨hsub, B, hc, hne, hss, hBeq.symm ▸ h3⟩
    exact ⟨fun B' h1 h2 h3 => hnot B' h1 h2 (Or.inl h3),
      fun B' h1 h2 h3 => hnot B' h1 h2 (Or.inr h3)⟩

/-- Existence of the finite `pcClassTable` (Type 3) for `(d, w)`. -/
theorem exists_pcClassTable {d m : ℕ} [NeZero m]
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) :
    ∃ tbl : List (List ℕ × List ℕ),
      ∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
        (domListSet d D).Nontrivial →
        hsub.subtypeAlg.IsBinAbsFree → hsub.subtypeAlg.IsCentralFree →
        match tbl.lookup (canonDom d D) with
        | some C =>
          C = canonDom d C ∧ (domListSet d C).Nonempty ∧ domListSet d C ⊂ domListSet d D ∧
          ∃ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ)
            (a₀ : domListSet d D),
            hθ.quotAlg.IsPolynomiallyComplete ∧
            ∀ b : domListSet d D, b.val ∈ domListSet d C ↔ (a₀, b) ∈ θ
        | none =>
          ∀ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ),
            θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete := by
  classical
  let P (S : Set (Fin d)) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg S) (C : List ℕ) : Prop :=
    C = canonDom d C ∧ (domListSet d C).Nonempty ∧ domListSet d C ⊂ S ∧
    ∃ (θ : SetRel S S) (hθ : hsub.subtypeAlg.IsCong θ) (a₀ : S),
      hθ.quotAlg.IsPolynomiallyComplete ∧ ∀ b : S, b.val ∈ domListSet d C ↔ (a₀, b) ∈ θ
  obtain ⟨tbl, htbl⟩ := exists_domTable (d := d) fun S =>
    if h : ∃ hsub C, P S hsub C then some h.choose_spec.choose else none
  refine ⟨tbl, fun D hsub _ _ _ => ?_⟩
  rw [htbl]
  split_ifs with h
  · exact h.choose_spec.choose_spec
  · intro θ hθ hθne hPC
    obtain ⟨⟨a₀, b₀⟩, hab⟩ := Set.nonempty_compl.mpr hθne
    obtain ⟨C, hc, hne, hss, hmem⟩ := exists_canonDom_of_ssubset
      (X := {b : domListSet d D | (a₀, b) ∈ θ}) ⟨a₀, hθ.1.refl a₀⟩
      fun hU => hab (Set.eq_univ_iff_forall.mp hU b₀)
    exact h ⟨hsub, C, hc, hne, hss, θ, hθ, a₀, hPC, hmem⟩

/-- Encode the minimal prime-linear quotient of a nontrivial BAF+CF no-PC `w`-subalgebra `S` as a
nonempty list of `(prime, lookupTable)` coordinate pairs. -/
theorem exists_minLinearCoords {d m : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    {S : Set (Fin d)} (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg S)
    (hnt : S.Nontrivial) (hBAF : hsub.subtypeAlg.IsBinAbsFree)
    (hCF : hsub.subtypeAlg.IsCentralFree)
    (hnoPC : ∀ (θ : SetRel S S) (hθ : hsub.subtypeAlg.IsCong θ),
      θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) :
    ∃ coords : List (ℕ × List ℕ),
      coords ≠ [] ∧
      (∀ c ∈ coords, c.1.Prime ∧ c.1 ≤ d ∧ c.1 ∣ m - 1 ∧ c.2.length = d ∧ ∀ v ∈ c.2, v < c.1) ∧
      let hlin := IdemAlg.isCong_minLinearCong hsub.subtypeAlg
      ∃ e : Quotient hlin.setoid ≃ ∀ j : Fin coords.length, ZMod coords[j].1,
        (∀ a : S, ∀ j : Fin coords.length,
          (e (Quotient.mk hlin.setoid a) j).val = coords[j].2.getD a.val.val 0) ∧
        (∀ x : Fin m → Quotient hlin.setoid,
          e (hlin.quotAlg.op (IdemAlg.wnuOp m) x) = fun j => ∑ r : Fin m, e (x r) j) := by
  classical
  have : Nonempty S := hnt.nonempty.to_subtype
  obtain ⟨hl, ⟨r, q, hq, e, he⟩, hprop⟩ := IdemAlg.minLinearCong_spec hsub.subtypeAlg
  have hcard : 2 ≤ Nat.card S :=
    Finite.one_lt_card_iff_nontrivial.mpr (Set.nontrivial_coe_sort.mpr hnt)
  have hne := (hprop (hspec.subtype hsub) hcard hBAF hCF hnoPC).1
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 => hne <| Set.eq_univ_of_forall fun ⟨a, b⟩ =>
    Quotient.exact (s := hl.setoid) (e.injective (funext fun j => absurd j.isLt (by omega)))
  have : ∀ i : Fin r, NeZero (q i) := fun i => ⟨(hq i).ne_zero⟩
  have hq_le (j : Fin r) : q j ≤ d :=
    calc q j = Fintype.card (ZMod (q j)) := (ZMod.card _).symm
      _ ≤ Fintype.card (∀ i : Fin r, ZMod (q i)) :=
        Fintype.card_le_of_injective _ (Pi.single_injective (M := fun i => ZMod (q i)) j)
      _ = Fintype.card (Quotient hl.setoid) := Fintype.card_congr e.symm
      _ ≤ Fintype.card S := Fintype.card_le_of_surjective _ Quotient.mk_surjective
      _ ≤ d := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
  let coords : List (ℕ × List ℕ) := List.ofFn fun j : Fin r =>
    (q j, List.ofFn fun i : Fin d =>
      if hi : i ∈ S then (e (Quotient.mk hl.setoid ⟨i, hi⟩) j).val else 0)
  have hlen : coords.length = r := List.length_ofFn
  have hq_eq (j : Fin coords.length) : coords[j].1 = q ⟨j.val, hlen ▸ j.isLt⟩ := by
    simp only [coords, Fin.getElem_fin, List.getElem_ofFn]
  let hcv {a b : ℕ} : (hab : a = b) → (x : ZMod a) → (cast (congrArg ZMod hab) x).val = x.val
    | rfl, _ => rfl
  let hcs {a b : ℕ} : (hab : a = b) → (g : Fin m → ZMod a) →
      cast (congrArg ZMod hab) (∑ s, g s) = ∑ s, cast (congrArg ZMod hab) (g s)
    | rfl, _ => rfl
  refine ⟨coords, fun h0 => hr.ne ((List.length_eq_zero_iff.mpr h0).symm.trans hlen),
    fun c hc => ?_,
    { toFun := fun u j => cast (congrArg ZMod (hq_eq j).symm) (e u ⟨j.val, hlen ▸ j.isLt⟩)
      invFun := fun f => e.symm fun i =>
        cast (congrArg ZMod (hq_eq ⟨i.val, hlen.symm ▸ i.isLt⟩))
          (f ⟨i.val, hlen.symm ▸ i.isLt⟩)
      left_inv := fun u => by
        simp only [cast_cast, cast_eq]
        exact e.symm_apply_apply u
      right_inv := fun f => funext fun j => by
        simp only [Equiv.apply_symm_apply, cast_cast, cast_eq] },
    fun a j => ?_, fun x => funext fun j => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    have : Fact (q j).Prime := ⟨hq j⟩
    refine ⟨hq j, hq_le j, IdemAlg.prime_dvd_sub_one_of_nonzero_wnuSum hl.quotAlg (hq j)
        (fun u => e u j) (fun x => congrFun (he x) j)
        ⟨e.symm (Pi.single j 1), by
          simp only [Equiv.apply_symm_apply, Pi.single_eq_same, ne_eq, one_ne_zero,
            not_false_eq_true]⟩,
      List.length_ofFn, fun v hv => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    split_ifs
    · exact ZMod.val_lt _
    · exact (hq j).pos
  · simp only [Equiv.coe_fn_mk, hcv, coords, Fin.getElem_fin, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ a.val.isLt)]
    simp only [List.getElem_ofFn, Fin.eta, dite_eq_left a.property]
  · simp only [Equiv.coe_fn_mk, congrFun (he x) ⟨j.val, hlen ▸ j.isLt⟩]
    exact hcs (hq_eq j).symm _

/-- Existence of the finite `linearTable` (Type 4) for `(d, w)` via `exists_minLinearCoords`. -/
theorem exists_linearTable {d m : ℕ} [NeZero m]
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m)) :
    ∃ tbl : List (List ℕ × List (ℕ × List ℕ)),
      ∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
        ((domListSet d D).Subsingleton → tbl.lookup (canonDom d D) = none) ∧
        ((domListSet d D).Nontrivial →
          hsub.subtypeAlg.IsBinAbsFree → hsub.subtypeAlg.IsCentralFree →
          (∀ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ),
            θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) →
          ∃ coords : List (ℕ × List ℕ),
            tbl.lookup (canonDom d D) = some coords ∧
            coords ≠ [] ∧
            (∀ c ∈ coords, c.1.Prime ∧ c.1 ≤ d ∧ c.1 ∣ m - 1 ∧ c.2.length = d ∧
              ∀ v ∈ c.2, v < c.1) ∧
            let hlin := IdemAlg.isCong_minLinearCong hsub.subtypeAlg
            ∃ e : Quotient hlin.setoid ≃ ∀ j : Fin coords.length, ZMod coords[j].1,
              (∀ a : domListSet d D, ∀ j : Fin coords.length,
                (e (Quotient.mk hlin.setoid a) j).val = coords[j].2.getD a.val.val 0) ∧
              (∀ x : Fin m → Quotient hlin.setoid,
                e (hlin.quotAlg.op (IdemAlg.wnuOp m) x) = fun j => ∑ r : Fin m, e (x r) j)) := by
  classical
  let P (S : Set (Fin d)) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg S)
      (coords : List (ℕ × List ℕ)) : Prop :=
    coords ≠ [] ∧
    (∀ c ∈ coords, c.1.Prime ∧ c.1 ≤ d ∧ c.1 ∣ m - 1 ∧ c.2.length = d ∧ ∀ v ∈ c.2, v < c.1) ∧
    let hlin := IdemAlg.isCong_minLinearCong hsub.subtypeAlg
    ∃ e : Quotient hlin.setoid ≃ ∀ j : Fin coords.length, ZMod coords[j].1,
      (∀ a : S, ∀ j : Fin coords.length,
        (e (Quotient.mk hlin.setoid a) j).val = coords[j].2.getD a.val.val 0) ∧
      (∀ x : Fin m → Quotient hlin.setoid,
        e (hlin.quotAlg.op (IdemAlg.wnuOp m) x) = fun j => ∑ r : Fin m, e (x r) j)
  obtain ⟨tbl, htbl⟩ := exists_domTable (d := d) fun S =>
    if h : S.Nontrivial ∧ ∃ hsub c, P S hsub c then some h.2.choose_spec.choose else none
  refine ⟨tbl, fun D hsub => ⟨fun hss => ?_, fun hnt hBAF hCF hnoPC => ?_⟩⟩
  · exact (htbl D).trans (dite_eq_right fun h => Set.not_nontrivial_iff.mpr hss h.1)
  · have h : (domListSet d D).Nontrivial ∧ ∃ hsub c, P (domListSet d D) hsub c :=
      ⟨hnt, hsub, exists_minLinearCoords hspec hsub hnt hBAF hCF hnoPC⟩
    exact ⟨_, (htbl D).trans (dite_eq_left h), h.2.choose_spec.choose_spec⟩

/-- Existence of the three finite domain-classification tables (`binAbsOrCenterTable`,
`pcClassTable`, `linearTable`), combining `exists_binAbsOrCenterTable`, `exists_pcClassTable`, and
`exists_linearTable`. -/
theorem exists_domTables {d m : ℕ} [NeZero m]
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m)) :
    ∃ (baTbl pcTbl : List (List ℕ × List ℕ)) (linTbl : List (List ℕ × List (ℕ × List ℕ))),
      let emptyTbl : TemplateTables := ⟨[], baTbl, pcTbl, linTbl, [], []⟩
      (∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
        (domListSet d D).Nontrivial →
        match emptyTbl.binAbsOrCenterTable.lookup (canonDom d D) with
        | some B =>
          B = canonDom d B ∧ (domListSet d B).Nonempty ∧ domListSet d B ⊂ domListSet d D ∧
          let B' : Set (domListSet d D) := {a | a.val ∈ domListSet d B}
          hsub.subtypeAlg.IsBinAbsorbing B' ∨ hsub.subtypeAlg.IsCentralSubalg B'
        | none => hsub.subtypeAlg.IsBinAbsFree ∧ hsub.subtypeAlg.IsCentralFree) ∧
      (∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
        (domListSet d D).Nontrivial →
        hsub.subtypeAlg.IsBinAbsFree → hsub.subtypeAlg.IsCentralFree →
        match emptyTbl.pcClassTable.lookup (canonDom d D) with
        | some C =>
          C = canonDom d C ∧ (domListSet d C).Nonempty ∧ domListSet d C ⊂ domListSet d D ∧
          ∃ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ)
            (a₀ : domListSet d D),
            hθ.quotAlg.IsPolynomiallyComplete ∧
            ∀ b : domListSet d D, b.val ∈ domListSet d C ↔ (a₀, b) ∈ θ
        | none =>
          ∀ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ),
            θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) ∧
      (∀ (D : List ℕ) (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d D)),
        ((domListSet d D).Subsingleton →
          emptyTbl.linearTable.lookup (canonDom d D) = none) ∧
        ((domListSet d D).Nontrivial →
          hsub.subtypeAlg.IsBinAbsFree → hsub.subtypeAlg.IsCentralFree →
          (∀ (θ : SetRel (domListSet d D) (domListSet d D)) (hθ : hsub.subtypeAlg.IsCong θ),
            θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) →
          ∃ coords : List (ℕ × List ℕ),
            emptyTbl.linearTable.lookup (canonDom d D) = some coords ∧
            coords ≠ [] ∧
            (∀ c ∈ coords, c.1.Prime ∧ c.1 ≤ d ∧ c.1 ∣ m - 1 ∧ c.2.length = d ∧
              ∀ v ∈ c.2, v < c.1) ∧
            let hlin := IdemAlg.isCong_minLinearCong hsub.subtypeAlg
            ∃ e : Quotient hlin.setoid ≃ ∀ j : Fin coords.length, ZMod coords[j].1,
              (∀ a : domListSet d D, ∀ j : Fin coords.length,
                (e (Quotient.mk hlin.setoid a) j).val = coords[j].2.getD a.val.val 0) ∧
              (∀ x : Fin m → Quotient hlin.setoid,
                e (hlin.quotAlg.op (IdemAlg.wnuOp m) x) = fun j => ∑ r : Fin m, e (x r) j))) := by
  obtain ⟨baTbl, hba⟩ := exists_binAbsOrCenterTable w hw_idem
  obtain ⟨pcTbl, hpc⟩ := exists_pcClassTable w hw_idem
  obtain ⟨linTbl, hlin⟩ := exists_linearTable w hw_idem hspec
  exact ⟨baTbl, pcTbl, linTbl, hba, hpc, hlin⟩

/-- Membership characterization of `allTuplesBounded r sd` when `sd.length ≤ r`. -/
theorem mem_allTuplesBounded_iff {r : ℕ} {sd : List (List ℕ)} (hr : sd.length ≤ r)
    {t : List ℕ} :
    t ∈ allTuplesBounded r sd ↔
      ∃ ht : t.length = sd.length,
        ∀ i : Fin sd.length, t[i.val]'(ht.symm ▸ i.isLt) ∈ sd[i.val] := by
  induction sd generalizing r t with
  | nil =>
    exact ⟨fun h => ⟨by
        simp only [allTuplesBounded, List.mem_singleton] at h
        simp only [h, List.length_nil], fun i => i.elim0⟩,
      fun ⟨ht, _⟩ => by simp only [allTuplesBounded, List.mem_singleton,
        List.eq_nil_of_length_eq_zero ht]⟩
  | cons dom rest ih =>
    cases r with
    | zero => exact absurd hr (Nat.not_succ_le_zero _)
    | succ r =>
      simp only [allTuplesBounded, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨a, ha, u, hu, rfl⟩
        obtain ⟨hlu, hru⟩ := (ih (Nat.le_of_succ_le_succ hr) (t := u)).mp hu
        refine ⟨by simp only [List.length_cons, hlu], fun i => ?_⟩
        refine Fin.cases ha (fun j => hru j) i
      · rintro ⟨ht, hmem⟩
        cases t with
        | nil => cases ht
        | cons a u =>
          exact ⟨a, hmem 0, u,
            (ih (Nat.le_of_succ_le_succ hr) (t := u)).mpr ⟨Nat.succ.inj ht, fun j => hmem j.succ⟩,
            rfl⟩

/-- `allTuplesBounded r sd` is duplicate-free when `sd.length ≤ r` and every domain list is
duplicate-free. -/
theorem nodup_allTuplesBounded {r : ℕ} {sd : List (List ℕ)} (hr : sd.length ≤ r)
    (hnd : ∀ dom ∈ sd, dom.Nodup) : (allTuplesBounded r sd).Nodup := by
  induction sd generalizing r with
  | nil => simp only [allTuplesBounded, List.nodup_singleton]
  | cons dom rest ih =>
    cases r with
    | zero => exact absurd hr (Nat.not_succ_le_zero _)
    | succ r =>
      have htnd := ih (Nat.le_of_succ_le_succ hr) fun l hl => hnd l (List.mem_cons_of_mem _ hl)
      refine List.nodup_flatMap.mpr ⟨fun _ _ => htnd.map fun _ _ h => (List.cons.inj h).2,
        (hnd dom List.mem_cons_self).pairwise_of_forall_ne fun _ _ _ _ hab _ h₁ h₂ => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨_, _, h⟩ := List.mem_map.mp h₂
      exact hab (List.cons.inj h).1.symm

/-- Finite list enumerating every canonical bounded-arity constraint key `(scopeDoms, tuples)` of
arity `≤ r_max` over canonical subsets of `{0, ..., d - 1}`. -/
def allConstraintKeys (d r_max : ℕ) : List (List (List ℕ) × List (List ℕ)) :=
  (Cslib.ForMathlib.List.listsUpTo (List.range d).sublists r_max).flatMap fun sd =>
    (allTuplesBounded r_max sd).sublists.map (sd, ·)

/-- Every bounded-arity constraint's `canonConstraintKey d r_max doms c` appears in
`allConstraintKeys d r_max`. -/
theorem mem_allConstraintKeys {d r_max : ℕ} (doms : List (List ℕ)) {c : MultiConstraint}
    (hlen : c.scope.length ≤ r_max) :
    canonConstraintKey d r_max doms c ∈ allConstraintKeys d r_max := by
  refine List.mem_flatMap.mpr ⟨_, Cslib.ForMathlib.List.mem_listsUpTo.mpr
      ⟨by simpa only [List.length_map] using hlen, fun dom hdom => ?_⟩,
    List.mem_map_of_mem (List.mem_sublists.mpr List.filter_sublist)⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hdom
  exact List.mem_sublists.mpr List.filter_sublist

/-- Domain-product relation represented by a canonical constraint key `key`. -/
def keyRel (d : ℕ) (key : List (List ℕ) × List (List ℕ)) :
    Set (∀ i : Fin key.1.length, domListSet d key.1[i.val]) :=
  {t | (List.ofFn fun i => (t i).val.val) ∈ key.2}

/-- Per-coordinate `wnuAlg` subalgebras for a canonical constraint key's domain list. -/
def keyAlg {d m : ℕ} [NeZero m] (w : (Fin m → Fin d) → Fin d)
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (sd : List (List ℕ))
    (hsub : ∀ i : Fin sd.length,
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d sd[i.val])) :
    ∀ i : Fin sd.length, IdemAlg (IdemAlg.wnuSig m) (domListSet d sd[i.val]) :=
  fun i => (hsub i).subtypeAlg

/-- Equivalence relating `canonConstraintKey d r_max I.domains c` to `c.domRelSet d I` and
`c.scopeAlg`, preserving `wnuOp m` and transporting subalgebra/subdirectness properties. -/
theorem canonConstraintKey_spec {d m r_max : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {I : MultiSortedCSP} (hpoly : I.HasPolymorphism d w)
    {c : MultiConstraint} (hc_wf : c.WellFormed d I.numVars) (hlen : c.scope.length ≤ r_max) :
    let key := canonConstraintKey d r_max I.domains c
    ∃ (hkl : key.1.length = c.scope.length)
      (_ : ∀ i : Fin key.1.length, domListSet d key.1[i.val] = I.domSet d c.scope[i.val])
      (hsub : ∀ i : Fin key.1.length,
        (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d key.1[i.val]))
      (Φ : (∀ i : Fin key.1.length, domListSet d key.1[i.val]) ≃
        (∀ j : Fin c.scope.length, I.domSet d c.scope[j.val])),
      (∀ t i, (Φ t ⟨i.val, hkl ▸ i.isLt⟩).val = (t i).val) ∧
      (∀ {n : ℕ} (f : (IdemAlg.wnuSig m).toLanguage.Functions n)
        (x : Fin n → ∀ i : Fin key.1.length, domListSet d key.1[i.val]),
        Φ ((IdemAlg.pi (keyAlg w hw_idem key.1 hsub)).op f x) =
          (IdemAlg.pi (c.scopeAlg d I w hw_idem hpoly hc_wf.1)).op f (Φ ∘ x)) ∧
      keyRel d key = Φ ⁻¹' c.domRelSet d I := by
  intro key
  have hkl : key.1.length = c.scope.length := List.length_map _
  have hdom (i : Fin key.1.length) : domListSet d key.1[i.val] = I.domSet d c.scope[i.val] := by
    simp only [key, canonConstraintKey, List.getElem_map, domListSet_canonDom]
    rfl
  have hsub (i : Fin key.1.length) :
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d key.1[i.val]) := by
    rw [hdom i]
    intro n f a ha
    rcases f with ⟨rfl⟩
    exact hpoly.1 _ (hc_wf.1 _ (List.getElem_mem (hkl ▸ i.isLt))) a ha
  let g (i : Fin key.1.length) :
      domListSet d key.1[i.val] ≃ I.domSet d c.scope[(finCongr hkl i).val] :=
    ⟨fun a => ⟨a.val, (hdom i) ▸ a.property⟩,
      fun a => ⟨a.val, (hdom i).symm ▸ a.property⟩, fun _ => rfl, fun _ => rfl⟩
  let Φ : (∀ i : Fin key.1.length, domListSet d key.1[i.val]) ≃
      (∀ j : Fin c.scope.length, I.domSet d c.scope[j.val]) :=
    Equiv.piCongr (Z := fun j : Fin c.scope.length => I.domSet d c.scope[j.val]) (finCongr hkl) g
  have hΦ_val (t) (i : Fin key.1.length) : (Φ t ⟨i.val, hkl ▸ i.isLt⟩).val = (t i).val :=
    congrArg Subtype.val <| Equiv.piCongr_apply_apply
      (Z := fun j : Fin c.scope.length => I.domSet d c.scope[j.val]) (finCongr hkl) g t i
  refine ⟨hkl, hdom, hsub, Φ, hΦ_val, ?_, Set.ext fun t => ?_⟩
  · intro n f x
    rcases f with ⟨rfl⟩
    funext j
    apply Subtype.ext
    simpa only [IdemAlg.pi_op, MultiConstraint.scopeAlg, MultiSortedCSP.domWNUAlg,
      IdemAlg.wnuAlg_op, keyAlg, IdemAlg.IsSubalg.subtypeAlg, Function.comp_apply] using
      (hΦ_val _ ⟨j.val, hkl.symm ▸ j.isLt⟩).trans (congrArg w (funext fun k =>
        (hΦ_val (x k) ⟨j.val, hkl.symm ▸ j.isLt⟩).symm))
  · have hof : (List.ofFn fun i : Fin key.1.length => (t i).val.val) =
        List.ofFn fun j : Fin c.scope.length => (Φ t j).val.val :=
      List.ext_getElem (by simp only [List.length_ofFn, hkl]) fun i hi _ => by
        simp only [List.getElem_ofFn]
        exact congrArg Fin.val (hΦ_val t ⟨i, by simpa only [List.length_ofFn] using hi⟩).symm
    have hbox : (List.ofFn fun i : Fin key.1.length => (t i).val.val) ∈
        allTuplesBounded r_max key.1 :=
      (mem_allTuplesBounded_iff (hkl.le.trans hlen)).mpr ⟨List.length_ofFn, fun i => by
        have hp : (t i).val.val ∈ key.1[i.val] := (t i).property
        simpa only [List.getElem_ofFn] using hp⟩
    simp only [keyRel, Set.mem_ofPred_eq, Set.mem_preimage, MultiConstraint.domRelSet,
      MultiConstraint.relSet]
    have hkey2 : key.2 = (allTuplesBounded r_max key.1).filter fun l => c.tuples.any (· == l) := rfl
    rw [hkey2, List.mem_filter, ← hof]
    simp only [hbox, true_and, List.any_eq_true, beq_iff_eq, exists_eq_right]

/-- Relation set on `pos.map Fin.val` representing a factor `(S, Q)` on `sd`. -/
noncomputable def keyFactorRel {d : ℕ} (sd : List (List ℕ)) (S : Set (Fin sd.length))
    (Q : Set (∀ i : S, domListSet d sd[i.val.val]))
    (pos : List (Fin sd.length)) :
    Set (∀ j : Fin (pos.map Fin.val).length,
      (⟨sd.length, sd, []⟩ : MultiSortedCSP).domSet d (pos.map Fin.val)[j.val]) :=
  {u | ∃ t : ∀ i : S, domListSet d sd[i.val.val],
    (fun i : S => ⟨(t i).val, (t i).property⟩) ∈ Q ∧
    ∀ (j : Fin pos.length) (hj : pos[j.val] ∈ S),
      (t ⟨pos[j.val], hj⟩).val = (u ⟨j.val, (List.length_map Fin.val).symm ▸ j.isLt⟩).val}

/-- Materialize a single critical factor `(S, Q)` on canonical domain box `sd` as a
`(posIdx, factorTuples)` table entry. -/
noncomputable def materializeKeyFactor (d : ℕ) (sd : List (List ℕ))
    (S : Set (Fin sd.length))
    (Q : Set (∀ i : S, domListSet d sd[i.val.val])) : List ℕ × List (List ℕ) :=
  open Classical in
  let pos : List (Fin sd.length) := (List.finRange sd.length).filter fun i => decide (i ∈ S)
  let posIdx : List ℕ := pos.map Fin.val
  (posIdx, (materializeConstraint d ⟨sd.length, sd, []⟩ posIdx (keyFactorRel sd S Q pos)).tuples)

/-- Correctness of reinstantiating a materialized critical factor `materializeKeyFactor d sd S Q`
onto a duplicate-free well-formed constraint `c`. -/
theorem materializeKeyFactor_spec {d m : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {I : MultiSortedCSP} (hpoly : I.HasPolymorphism d w)
    {c : MultiConstraint} (hc_wf : c.WellFormed d I.numVars) (hnd : c.scope.Nodup)
    {sd : List (List ℕ)} (hkl : sd.length = c.scope.length)
    (hdom : ∀ i : Fin sd.length, domListSet d sd[i.val] = I.domSet d c.scope[i.val])
    (hsub : ∀ i : Fin sd.length, (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d sd[i.val]))
    (S : Set (Fin sd.length)) (Q : Set (∀ i : S, domListSet d sd[i.val.val]))
    (hQ : IdemAlg.IsCriticalRel (fun i : S => (hsub i.val).subtypeAlg) Q) :
    let pf := materializeKeyFactor d sd S Q
    let f : MultiConstraint := ⟨pf.1.map fun i => c.scope.getD i 0, pf.2⟩
    f.scope.Nodup ∧ f.scope.length ≤ c.scope.length ∧ f.WellFormed d I.numVars ∧
    IsPolymorphism w (f.relSet d) ∧
    (∀ tup ∈ f.relSet d, ∀ j : Fin f.scope.length, tup j ∈ I.domSet d f.scope[j.val]) ∧
    ∃ idx : Fin f.scope.length → Fin sd.length,
      (∀ j, c.scope[(idx j).val] = f.scope[j.val]) ∧
      (∀ t : ∀ i : Fin sd.length, domListSet d sd[i.val],
        (fun j => (t (idx j)).val) ∈ f.relSet d ↔
          ∃ h : ∀ i : S, (t i.val).val ∈ domListSet d sd[i.val.val],
            (fun i : S => ⟨(t i.val).val, h i⟩) ∈ Q) ∧
      ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
        IdemAlg.IsCriticalRel (f.scopeAlg d I w hw_idem hpoly hfc) (f.domRelSet d I) := by
  classical
  intro pf f
  let pos : List (Fin sd.length) := (List.finRange sd.length).filter fun i => decide (i ∈ S)
  let posIdx : List ℕ := pos.map Fin.val
  let I₀ : MultiSortedCSP := ⟨sd.length, sd, []⟩
  let Q' := keyFactorRel sd S Q pos
  have hpos_nd : pos.Nodup := (List.nodup_finRange sd.length).filter _
  have hpos_mem (i : Fin sd.length) : i ∈ pos ↔ i ∈ S := by
    simp only [pos, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hflen : f.scope.length = pos.length := by
    simp only [f, pf, materializeKeyFactor, List.length_map, pos]
  have hplen : posIdx.length = pos.length := List.length_map Fin.val
  let idx : Fin f.scope.length → Fin sd.length := fun j => pos[j.val]'(hflen ▸ j.isLt)
  have hsc_eq (j : Fin f.scope.length) : c.scope[(idx j).val] = f.scope[j.val] := by
    simp only [f, pf, materializeKeyFactor, List.getElem_map]
    exact (List.getD_eq_getElem c.scope 0 (hkl ▸ (idx j).isLt)).symm
  have hpi_dom (j : Fin f.scope.length) :
      I₀.domSet d (posIdx[j.val]'(hplen.symm ▸ hflen ▸ j.isLt)) = I.domSet d f.scope[j.val] := by
    rw [← hsc_eq j, ← hdom (idx j)]
    ext a
    simp only [I₀, MultiSortedCSP.domSet, domListSet, Set.mem_ofPred_eq, posIdx, List.getElem_map]
    exact Iff.of_eq (congrArg (a.val ∈ ·) (List.getD_eq_getElem sd [] (idx j).isLt))
  let e : Fin f.scope.length ≃ S := Equiv.ofBijective
    (fun j => ⟨idx j, (hpos_mem _).mp (List.getElem_mem _)⟩)
    ⟨fun _ _ h => Fin.ext (hpos_nd.getElem_inj_iff.mp (congrArg Subtype.val h)), fun i => by
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp ((hpos_mem i.val).mpr i.property)
      exact ⟨⟨k, hflen.symm ▸ hk⟩, Subtype.ext hki⟩⟩
  let g (j : Fin f.scope.length) : I.domSet d f.scope[j.val] ≃ domListSet d sd[(e j).val.val] :=
    ⟨fun a => ⟨a.val, (hdom (idx j)).symm ▸ (hsc_eq j).symm ▸ a.property⟩,
      fun a => ⟨a.val, (hsc_eq j) ▸ (hdom (idx j)) ▸ a.property⟩, fun _ => rfl, fun _ => rfl⟩
  let Ψ := Equiv.piCongr (Z := fun i : S => domListSet d sd[i.val.val]) e g
  obtain ⟨hrel0, _, hwf0⟩ := materializeConstraint_spec (d := d) (I := I₀) (sc := posIdx) Q'
  have hrel (u : Fin f.scope.length → Fin d) : u ∈ f.relSet d ↔
      ∃ hu : ∀ j, u j ∈ I.domSet d f.scope[j.val], Ψ (fun j => ⟨u j, hu j⟩) ∈ Q := by
    have hfl : f.scope.length = posIdx.length := hflen.trans hplen.symm
    refine (mem_relSet_mk_iff (d := d) hfl u).trans ((hrel0 _).trans ?_)
    simp only [Q', keyFactorRel]
    constructor
    · rintro ⟨hu, t, htQ, ht⟩
      refine ⟨fun j => (hpi_dom j) ▸ hu ⟨j.val, hfl ▸ j.isLt⟩, ?_⟩
      have heq : Ψ (fun j => ⟨u j, (hpi_dom j) ▸ hu ⟨j.val, hfl ▸ j.isLt⟩⟩) =
          fun i : S => ⟨(t i).val, (t i).property⟩ :=
        funext fun i => Subtype.ext <| by
          obtain ⟨j, rfl⟩ := e.surjective i
          exact (congrArg Subtype.val (Equiv.piCongr_apply_apply
            (Z := fun i : S => domListSet d sd[i.val.val]) e g _ j)).trans
            (ht ⟨j.val, hflen ▸ j.isLt⟩ ((hpos_mem (idx j)).mp (List.getElem_mem _))).symm
      exact heq.symm ▸ htQ
    · rintro ⟨hu, hΨ⟩
      refine ⟨fun j => (hpi_dom ⟨j.val, hfl.symm ▸ j.isLt⟩).symm ▸ hu _,
        Ψ fun j => ⟨u j, hu j⟩, hΨ, fun j hj => ?_⟩
      have h1 := Equiv.piCongr_apply_apply (Z := fun i : S => domListSet d sd[i.val.val])
        e g (fun j => ⟨u j, hu j⟩) ⟨j.val, hflen.symm ▸ j.isLt⟩
      exact congrArg Subtype.val h1
  have hf_nd : f.scope.Nodup := List.nodup_iff_injective_getElem.mpr fun j₁ j₂ hj =>
    Fin.ext (hpos_nd.getElem_inj_iff.mp (Fin.ext <|
      hnd.getElem_inj_iff.mp ((hsc_eq j₁).trans (hj.trans (hsc_eq j₂).symm))))
  have hf_lt : ∀ x ∈ f.scope, x < I.numVars := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hsc_eq ⟨j, hj⟩) ▸ hc_wf.1 _ (List.getElem_mem (hkl ▸ (idx ⟨j, hj⟩).isLt))
  have hf_wf : f.WellFormed d I.numVars := ⟨hf_lt, fun l hl => by
    obtain ⟨hl1, hl2⟩ := (hwf0 fun x hx => let ⟨i, _, hi⟩ := List.mem_map.mp hx; hi ▸ i.isLt).2 l hl
    exact ⟨hl1.trans (hplen.trans hflen.symm), hl2⟩⟩
  have hf_crit : ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
      IdemAlg.IsCriticalRel (f.scopeAlg d I w hw_idem hpoly hfc) (f.domRelSet d I) := fun hfc => by
    have heq : f.domRelSet d I = Ψ ⁻¹' Q := Set.ext fun u =>
      (hrel _).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun j => (u j).property, h⟩⟩
    exact heq ▸ hQ.preimage_piCongr e g fun _ _ op _ => by
      rcases op with ⟨rfl⟩
      exact Subtype.ext rfl
  refine ⟨hf_nd, hflen.le.trans ((List.filter_sublist.length_le).trans (by
    simp only [List.length_finRange, hkl, le_refl])), hf_wf, fun a ha => ?_,
    fun u hu => ((hrel u).mp hu).1, idx, hsc_eq, fun t => (hrel _).trans ?_, hf_crit⟩
  · choose ha_dom haQ using fun k => (hrel (a k)).mp (ha k)
    have hmem := (hf_crit hf_lt).2.1.1 m (IdemAlg.wnuOp m) (fun k j => ⟨a k j, ha_dom k j⟩)
      fun k => (hrel _).mpr ⟨ha_dom k, haQ k⟩
    exact hmem
  · have hpt (ht : ∀ j : Fin f.scope.length, (t (idx j)).val ∈ I.domSet d f.scope[j.val]) :
        Ψ (fun j => ⟨(t (idx j)).val, ht j⟩) = fun i : S => t i.val := funext fun i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      exact Subtype.ext (congrArg Subtype.val <|
        Equiv.piCongr_apply_apply (Z := fun i : S => domListSet d sd[i.val.val])
          e g (fun j => ⟨(t (idx j)).val, ht j⟩) j)
    exact ⟨fun ⟨ht, h⟩ => ⟨fun i => (t i.val).property, hpt ht ▸ h⟩, fun ⟨_, h⟩ =>
      ⟨fun j => (hsc_eq j) ▸ (hdom (idx j)) ▸ (t (idx j)).property, (hpt _).symm ▸ h⟩⟩

/-- Transport `IsSubalg` and `IsSubdirectPi` from `c.domRelSet d I` back along `Φ`. -/
theorem keyRel_isSubalg_and_subdirect {d m : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {I : MultiSortedCSP} (hpoly : I.HasPolymorphism d w)
    {c : MultiConstraint} (hc_wf : c.WellFormed d I.numVars)
    (hpc : IsPolymorphism w (c.relSet d)) (hsd : IdemAlg.IsSubdirectPi (c.domRelSet d I))
    {key : List (List ℕ) × List (List ℕ)} (hkl : key.1.length = c.scope.length)
    (hdom : ∀ i : Fin key.1.length, domListSet d key.1[i.val] = I.domSet d c.scope[i.val])
    (hsub : ∀ i : Fin key.1.length,
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d key.1[i.val]))
    (Φ : (∀ i : Fin key.1.length, domListSet d key.1[i.val]) ≃
      (∀ j : Fin c.scope.length, I.domSet d c.scope[j.val]))
    (hΦ_val : ∀ t i, (Φ t ⟨i.val, hkl ▸ i.isLt⟩).val = (t i).val)
    (hΦ_op : ∀ {n : ℕ} (f : (IdemAlg.wnuSig m).toLanguage.Functions n)
      (x : Fin n → ∀ i : Fin key.1.length, domListSet d key.1[i.val]),
      Φ ((IdemAlg.pi (keyAlg w hw_idem key.1 hsub)).op f x) =
        (IdemAlg.pi (c.scopeAlg d I w hw_idem hpoly hc_wf.1)).op f (Φ ∘ x))
    (hR_eq : keyRel d key = Φ ⁻¹' c.domRelSet d I) :
    (IdemAlg.pi (keyAlg w hw_idem key.1 hsub)).IsSubalg (keyRel d key) ∧
    IdemAlg.IsSubdirectPi (keyRel d key) := by
  refine ⟨fun n op x hx => ?_, fun i a => ?_⟩
  · rw [hR_eq, Set.mem_preimage, hΦ_op]
    cases op with
    | up h =>
      subst h
      exact hpc (fun k j => (Φ (x k) j).val) fun k => by
        have hk := hx k
        rwa [hR_eq] at hk
  · obtain ⟨u, hu, hui⟩ := hsd ⟨i.val, hkl ▸ i.isLt⟩ ⟨a.val, hdom i ▸ a.property⟩
    refine ⟨Φ.symm u, by rwa [hR_eq, Set.mem_preimage, Equiv.apply_symm_apply], Subtype.ext ?_⟩
    have h1 := (hΦ_val (Φ.symm u) i).symm
    rw [Φ.apply_symm_apply] at h1
    exact h1.trans (congrArg Subtype.val hui)

/-- Existence of the finite bounded-arity `critDecompTable`. -/
theorem exists_critDecompTable {d m : ℕ} [NeZero m] (r_max : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) :
    ∃ critTbl : List ((List (List ℕ) × List (List ℕ)) × List (List ℕ × List (List ℕ))),
      let t : TemplateTables := ⟨[], [], [], [], critTbl, []⟩
      ∀ (I : MultiSortedCSP), I.WellFormed d →
          ∀ (hpoly : I.HasPolymorphism d w) (c : MultiConstraint)
            (hc_wf : c.WellFormed d I.numVars),
          c.scope.Nodup → c.scope.length ≤ r_max → IsPolymorphism w (c.relSet d) →
          (∀ tup ∈ c.relSet d, ∀ i : Fin c.scope.length, tup i ∈ I.domSet d c.scope[i.val]) →
          IdemAlg.IsSubdirectPi (c.domRelSet d I) →
        let cs := critDecomposeConstraint d r_max t I.domains c
        (∀ f ∈ cs,
          f.scope.Nodup ∧ f.scope.length ≤ c.scope.length ∧ f.WellFormed d I.numVars ∧
          IsPolymorphism w (f.relSet d) ∧
          (∀ tup ∈ f.relSet d, ∀ i : Fin f.scope.length, tup i ∈ I.domSet d f.scope[i.val]) ∧
          (∃ idx : Fin f.scope.length → Fin c.scope.length,
            (∀ i, c.scope[(idx i).val] = f.scope[i.val]) ∧
            ∀ tup : Fin c.scope.length → Fin d, tup ∈ c.relSet d → tup ∘ idx ∈ f.relSet d) ∧
          ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
            IdemAlg.IsCriticalRel (f.scopeAlg d I w hw_idem hpoly hfc) (f.domRelSet d I)) ∧
        (∀ σ : Fin I.numVars → Fin d, (∀ x, σ x ∈ I.domSet d x.val) →
          ((fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hc_wf.1 _ (List.getElem_mem i.isLt)⟩) ∈
            c.relSet d ↔
           ∀ f ∈ cs, ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
             (fun i : Fin f.scope.length => σ ⟨f.scope[i.val], hfc _ (List.getElem_mem i.isLt)⟩) ∈
               f.relSet d)) ∧
        (cs = [] ↔ c.domRelSet d I = Set.univ) := by
  classical
  let Good (key : List (List ℕ) × List (List ℕ)) : Prop :=
    keyRel d key ≠ Set.univ ∧
    ∃ hsub : ∀ i : Fin key.1.length,
        (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d key.1[i.val]),
      (IdemAlg.pi (keyAlg w hw_idem key.1 hsub)).IsSubalg (keyRel d key) ∧
      IdemAlg.IsSubdirectPi (keyRel d key)
  let mk (key : List (List ℕ) × List (List ℕ)) : List (List ℕ × List (List ℕ)) :=
    if h : Good key then
      let hex := IdemAlg.exists_inter_isCriticalRel_of_isSubdirectPi
        (keyAlg w hw_idem key.1 h.2.choose) h.2.choose_spec.1 h.2.choose_spec.2
      List.ofFn fun k : Fin hex.choose =>
        materializeKeyFactor d key.1 (hex.choose_spec.choose k)
          (hex.choose_spec.choose_spec.choose k)
    else []
  refine ⟨(allConstraintKeys d r_max).map fun k => (k, mk k),
    fun I _ hpoly c hc_wf hnd hlen hpc hc_dom hsd => ?_⟩
  set key := canonConstraintKey d r_max I.domains c
  obtain ⟨hkl, hdom, hsub, Φ, hΦ_val, hΦ_op, hR_eq⟩ :=
    canonConstraintKey_spec hw_idem hpoly hc_wf hlen
  have hlu : critDecomposeConstraint d r_max ⟨[], [], [], [], (allConstraintKeys d r_max).map
      fun k => (k, mk k), []⟩ I.domains c =
      (mk key).map fun pf => ⟨pf.1.map fun i => c.scope.getD i 0, pf.2⟩ := by
    dsimp only [critDecomposeConstraint]
    rw [show canonConstraintKey d r_max I.domains c = key from rfl,
      Cslib.ForMathlib.List.lookup_map_prodMk _ mk,
      ite_eq_left (mem_allConstraintKeys I.domains hlen)]
  obtain ⟨hR_sub, hR_sd⟩ := keyRel_isSubalg_and_subdirect hw_idem hpoly hc_wf hpc hsd hkl hdom hsub
    Φ hΦ_val hΦ_op hR_eq
  dsimp only
  rw [hlu]
  by_cases hU : c.domRelSet d I = Set.univ
  · have hmk : mk key = [] := dite_eq_right fun h => h.1 (by rw [hR_eq, hU, Set.preimage_univ])
    rw [hmk, List.map_nil]
    refine ⟨fun _ h => (List.not_mem_nil h).elim,
      fun σ hσ => ⟨fun _ _ h _ => (List.not_mem_nil h).elim, fun _ => ?_⟩,
      fun _ => hU, fun _ => rfl⟩
    exact Set.eq_univ_iff_forall.mp hU fun i => ⟨σ _, hσ _⟩
  · have hG : Good key := ⟨fun h => hU (Φ.surjective.preimage_injective (hR_eq.symm.trans h)),
      hsub, hR_sub, hR_sd⟩
    let hex := IdemAlg.exists_inter_isCriticalRel_of_isSubdirectPi
      (keyAlg w hw_idem key.1 hG.2.choose) hG.2.choose_spec.1 hG.2.choose_spec.2
    obtain ⟨hcrit, hinter⟩ := hex.choose_spec.choose_spec.choose_spec
    have hfac (k : Fin hex.choose) := materializeKeyFactor_spec hw_idem hpoly hc_wf hnd hkl hdom
      hG.2.choose (hex.choose_spec.choose k) (hex.choose_spec.choose_spec.choose k) (hcrit k)
    have hmk : mk key = List.ofFn fun k : Fin hex.choose =>
        materializeKeyFactor d key.1 (hex.choose_spec.choose k)
          (hex.choose_spec.choose_spec.choose k) := dite_eq_left hG
    rw [hmk]
    refine ⟨fun f hf => ?_, fun σ hσ => ?_, ⟨fun hem => ?_, fun h => (hU h).elim⟩⟩
    · obtain ⟨_, hpf, rfl⟩ := List.mem_map.mp hf
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hpf
      obtain ⟨h1, h2, h3, h4, h5, idx, hsc, hiff, h6⟩ := hfac k
      exact ⟨h1, h2, h3, h4, h5, ⟨fun j => ⟨(idx j).val, hkl ▸ (idx j).isLt⟩, hsc,
        fun tup ht => by
          let t' : ∀ i : Fin key.1.length, domListSet d key.1[i.val] :=
            fun i => ⟨tup ⟨i.val, hkl ▸ i.isLt⟩, (hdom i).symm ▸ hc_dom tup ht _⟩
          have ht' : t' ∈ keyRel d key := by
            rw [hR_eq, Set.mem_preimage, MultiConstraint.domRelSet, Set.mem_ofPred_eq]
            have heq : (fun j : Fin c.scope.length => (Φ t' j).val) = tup :=
              funext fun j => hΦ_val t' ⟨j.val, hkl.symm ▸ j.isLt⟩
            exact heq ▸ ht
          exact (hiff t').mpr ⟨fun i => (t' i.val).property,
            (Set.ext_iff.mp hinter t').mp ht' k⟩⟩, h6⟩
    · let u : ∀ i : Fin key.1.length, domListSet d key.1[i.val] := fun i =>
        ⟨σ ⟨c.scope[i.val], hc_wf.1 _ (List.getElem_mem (hkl ▸ i.isLt))⟩, by
          rw [hdom i]
          exact hσ ⟨c.scope[i.val], hc_wf.1 _ (List.getElem_mem (hkl ▸ i.isLt))⟩⟩
      have hleft : (fun i : Fin c.scope.length => σ ⟨c.scope[i.val],
          hc_wf.1 _ (List.getElem_mem i.isLt)⟩) ∈ c.relSet d ↔ u ∈ keyRel d key := by
        rw [hR_eq, Set.mem_preimage, MultiConstraint.domRelSet, Set.mem_ofPred_eq]
        exact Iff.of_eq (congrArg (· ∈ c.relSet d) (funext fun j =>
          (hΦ_val u ⟨j.val, hkl.symm ▸ j.isLt⟩).symm))
      rw [hleft, Set.ext_iff.mp hinter u]
      refine ⟨fun h f hf _ => ?_, fun h k => ?_⟩
      · obtain ⟨_, hpf, rfl⟩ := List.mem_map.mp hf
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hpf
        obtain ⟨_, _, _, _, _, idx, hsc, hiff, _⟩ := hfac k
        convert (hiff u).mpr ⟨fun i => (u i.val).property, h k⟩ using 1
        exact funext fun j => congrArg σ (Fin.ext (hsc j).symm)
      · obtain ⟨_, _, hwfF, _, _, idx, hsc, hiff, _⟩ := hfac k
        refine ((hiff u).mp ?_).2
        convert h _ (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨k, rfl⟩)) hwfF.1 using 1
        exact funext fun j => congrArg σ (Fin.ext (hsc j))
    · have hn0 : hex.choose = 0 := by
        have := congrArg List.length hem
        simpa only [List.length_map, List.length_ofFn, List.length_nil] using this
      exact (hG.1 (hinter.trans (Set.eq_univ_of_forall fun _ k => absurd k.isLt (by omega)))).elim

/-- Relation on `List.range key.1.length` representing the intersection of all strict
`w`-subalgebra covers of `keyRel d key`. -/
def keyCoverRel {d m : ℕ} [NeZero m] (w : (Fin m → Fin d) → Fin d)
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (key : List (List ℕ) × List (List ℕ))
    (hsub : ∀ i : Fin key.1.length,
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d key.1[i.val])) :
    Set (∀ i : Fin (List.range key.1.length).length,
      (⟨key.1.length, key.1, []⟩ : MultiSortedCSP).domSet d (List.range key.1.length)[i.val]) :=
  {u | (fun i : Fin key.1.length => ⟨(u ⟨i.val, List.length_range.symm ▸ i.isLt⟩).val, by
      have hp := (u ⟨i.val, List.length_range.symm ▸ i.isLt⟩).property
      simpa only [MultiSortedCSP.domSet, domListSet, Set.mem_ofPred_eq, List.getElem_range,
        List.getD_eq_getElem key.1 [] i.isLt] using hp⟩) ∈
    ⋂₀ {R' | (IdemAlg.pi (keyAlg w hw_idem key.1 hsub)).IsSubalg R' ∧ keyRel d key ⊂ R'}}

/-- Existence of the finite bounded-arity `uniqueCoverTable`. -/
theorem exists_uniqueCoverTable {d m : ℕ} [NeZero m] (r_max : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) :
    ∃ covTbl : List ((List (List ℕ) × List (List ℕ)) × List (List ℕ)),
      let t : TemplateTables := ⟨[], [], [], [], [], covTbl⟩
      ∀ (I : MultiSortedCSP), I.WellFormed d →
          ∀ (hpoly : I.HasPolymorphism d w) (c : MultiConstraint)
            (hc_wf : c.WellFormed d I.numVars),
          c.scope.Nodup → c.scope.length ≤ r_max → IsPolymorphism w (c.relSet d) →
          IdemAlg.IsCriticalRel (c.scopeAlg d I w hw_idem hpoly hc_wf.1) (c.domRelSet d I) →
        let cStar := uniqueCoverConstraint d r_max t I.domains c
        cStar.scope = c.scope ∧
        cStar.WellFormed d I.numVars ∧
        IsPolymorphism w (cStar.relSet d) ∧
        (∀ tup ∈ cStar.relSet d, ∀ i : Fin cStar.scope.length,
          tup i ∈ I.domSet d cStar.scope[i.val]) ∧
        (∀ tup : Fin c.scope.length → Fin d,
          tup ∈ cStar.relSet d ↔
            ∃ ht : ∀ i, tup i ∈ I.domSet d c.scope[i.val],
              (fun i => ⟨tup i, ht i⟩) ∈ c.uniqueCover d I w hw_idem hpoly hc_wf.1) ∧
        c.domRelSet d I ⊂ ({ cStar with scope := c.scope } : MultiConstraint).domRelSet d I := by
  classical
  let mk (key : List (List ℕ) × List (List ℕ)) : List (List ℕ) :=
    if h : ∀ i : Fin key.1.length,
        (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d key.1[i.val]) then
      (materializeConstraint d ⟨key.1.length, key.1, []⟩ (List.range key.1.length)
        (keyCoverRel w hw_idem key h)).tuples
    else []
  refine ⟨(allConstraintKeys d r_max).map fun k => (k, mk k),
    fun I _ hpoly c hc_wf _ hlen _ hcrit => ?_⟩
  set key := canonConstraintKey d r_max I.domains c
  obtain ⟨hkl, hdom, hsub, Φ, hΦ_val, hΦ_op, hR_eq⟩ :=
    canonConstraintKey_spec hw_idem hpoly hc_wf hlen
  let cStar := uniqueCoverConstraint d r_max ⟨[], [], [], [], [],
    (allConstraintKeys d r_max).map fun k => (k, mk k)⟩ I.domains c
  have htu : cStar.tuples = mk key := by
    dsimp only [cStar, uniqueCoverConstraint]
    rw [show canonConstraintKey d r_max I.domains c = key from rfl,
      Cslib.ForMathlib.List.lookup_map_prodMk _ mk,
      ite_eq_left (mem_allConstraintKeys I.domains hlen),
      Option.getD_some]
  let I₀ : MultiSortedCSP := ⟨key.1.length, key.1, []⟩
  let sc := List.range key.1.length
  let A := IdemAlg.pi (keyAlg w hw_idem key.1 hsub)
  let Rstar := keyCoverRel w hw_idem key hsub
  obtain ⟨hrel0, _, hwf0⟩ := materializeConstraint_spec (d := d) (I := I₀) (sc := sc) Rstar
  have hmk : mk key = (materializeConstraint d I₀ sc Rstar).tuples := dite_eq_left hsub
  have hcov_eq : (⋂₀ {R' | A.IsSubalg R' ∧ keyRel d key ⊂ R'}) =
      Φ ⁻¹' c.uniqueCover d I w hw_idem hpoly hc_wf.1 := by
    rw [hR_eq]
    exact IdemAlg.sInter_strictSuper_preimage Φ hΦ_op
  have hrel (tup : Fin c.scope.length → Fin d) :
      tup ∈ cStar.relSet d ↔
        ∃ ht : ∀ i, tup i ∈ I.domSet d c.scope[i.val],
          (fun i => ⟨tup i, ht i⟩) ∈ c.uniqueCover d I w hw_idem hpoly hc_wf.1 := by
    have hscl : sc.length = c.scope.length := List.length_range.trans hkl
    have hmc : tup ∈ cStar.relSet d ↔
        (fun i : Fin sc.length => tup (i.cast hscl)) ∈
          (materializeConstraint d I₀ sc Rstar).relSet d := by
      change tup ∈ (⟨c.scope, cStar.tuples⟩ : MultiConstraint).relSet d ↔ _
      rw [htu, hmk]
      exact mem_relSet_mk_iff hscl.symm tup
    refine hmc.trans ((hrel0 _).trans ?_)
    simp only [Rstar, keyCoverRel]
    have hdom0 (i : Fin key.1.length) :
        I₀.domSet d (sc[i.val]'(List.length_range.symm ▸ i.isLt)) =
          I.domSet d (c.scope[i.val]'(hkl ▸ i.isLt)) := by
      rw [← hdom i]
      simp only [I₀, MultiSortedCSP.domSet, domListSet, sc, List.getElem_range,
        List.getD_eq_getElem key.1 [] i.isLt]
      rfl
    refine ⟨fun ⟨ht, hu⟩ => ⟨fun i =>
        hdom0 ⟨i.val, hkl.symm ▸ i.isLt⟩ ▸ ht ⟨i.val, hscl.symm ▸ i.isLt⟩, ?_⟩,
      fun ⟨ht, hu⟩ => ⟨fun i =>
        (hdom0 ⟨i.val, by simpa only [sc, List.length_range] using i.isLt⟩).symm ▸
          ht ⟨i.val, hscl ▸ i.isLt⟩, ?_⟩⟩
    · rw [hcov_eq] at hu
      let v : ∀ i : Fin key.1.length, domListSet d key.1[i.val] :=
        fun i => ⟨tup ⟨i.val, hkl ▸ i.isLt⟩, (hdom i).symm ▸ hdom0 i ▸
          ht ⟨i.val, List.length_range.symm ▸ i.isLt⟩⟩
      have heq : (fun i : Fin c.scope.length => (⟨tup i,
            hdom0 ⟨i.val, hkl.symm ▸ i.isLt⟩ ▸ ht ⟨i.val, hscl.symm ▸ i.isLt⟩⟩ :
            I.domSet d c.scope[i.val])) = Φ v :=
        funext fun j => Subtype.ext (by
          simpa only [v, Fin.eta] using (hΦ_val v ⟨j.val, hkl.symm ▸ j.isLt⟩).symm)
      rw [heq]
      exact hu
    · rw [hcov_eq]
      let v : ∀ i : Fin key.1.length, domListSet d key.1[i.val] :=
        fun i => ⟨tup ⟨i.val, hkl ▸ i.isLt⟩, (hdom i).symm ▸ ht ⟨i.val, hkl ▸ i.isLt⟩⟩
      have heq : (fun i : Fin c.scope.length => (⟨tup i, ht i⟩ : I.domSet d c.scope[i.val])) =
          Φ v :=
        funext fun j => Subtype.ext (by
          simpa only [v, Fin.eta] using (hΦ_val v ⟨j.val, hkl.symm ▸ j.isLt⟩).symm)
      rw [heq] at hu
      exact hu
  obtain ⟨hstar_sub, hstar_ss, _⟩ := hcrit.2.1.uniqueCover_spec
  refine ⟨rfl, ⟨hc_wf.1, fun l hl => ?_⟩, fun a ha => ?_, fun tup ht => ((hrel tup).mp ht).1, hrel,
    ?_⟩
  · obtain ⟨hl1, hl2⟩ := (hwf0 fun x hx => List.mem_range.mp hx).2 l (hmk ▸ htu ▸ hl)
    exact ⟨hl1.trans (List.length_range.trans hkl), hl2⟩
  · choose ha_dom haU using fun k => (hrel (a k)).mp (ha k)
    exact (hrel _).mpr ⟨fun i => hpoly.1 _ (hc_wf.1 _ (List.getElem_mem i.isLt)) _ (ha_dom · i),
      hstar_sub m (IdemAlg.wnuOp m) (fun k i => ⟨a k i, ha_dom k i⟩) haU⟩
  · rwa [show ({ cStar with scope := c.scope } : MultiConstraint).domRelSet d I =
        c.uniqueCover d I w hw_idem hpoly hc_wf.1 from
      Set.ext fun u => (hrel _).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => (u i).property, h⟩⟩]

/-- Existence of the finite bounded-arity `critDecompTable` and `uniqueCoverTable` via
`exists_critDecompTable` and `exists_uniqueCoverTable`. -/
theorem exists_constraintTables {d m : ℕ} [NeZero m] (r_max : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) :
    ∃ (critTbl : List ((List (List ℕ) × List (List ℕ)) × List (List ℕ × List (List ℕ))))
      (covTbl : List ((List (List ℕ) × List (List ℕ)) × List (List ℕ))),
      let t : TemplateTables := ⟨[], [], [], [], critTbl, covTbl⟩
      (∀ (I : MultiSortedCSP), I.WellFormed d →
          ∀ (hpoly : I.HasPolymorphism d w) (c : MultiConstraint)
            (hc_wf : c.WellFormed d I.numVars),
          c.scope.Nodup → c.scope.length ≤ r_max → IsPolymorphism w (c.relSet d) →
          (∀ t ∈ c.relSet d, ∀ i : Fin c.scope.length, t i ∈ I.domSet d c.scope[i.val]) →
          IdemAlg.IsSubdirectPi (c.domRelSet d I) →
        let cs := critDecomposeConstraint d r_max t I.domains c
        (∀ f ∈ cs,
          f.scope.Nodup ∧ f.scope.length ≤ c.scope.length ∧ f.WellFormed d I.numVars ∧
          IsPolymorphism w (f.relSet d) ∧
          (∀ tup ∈ f.relSet d, ∀ i : Fin f.scope.length, tup i ∈ I.domSet d f.scope[i.val]) ∧
          (∃ idx : Fin f.scope.length → Fin c.scope.length,
            (∀ i, c.scope[(idx i).val] = f.scope[i.val]) ∧
            ∀ tup : Fin c.scope.length → Fin d, tup ∈ c.relSet d → tup ∘ idx ∈ f.relSet d) ∧
          ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
            IdemAlg.IsCriticalRel (f.scopeAlg d I w hw_idem hpoly hfc) (f.domRelSet d I)) ∧
        (∀ σ : Fin I.numVars → Fin d, (∀ x, σ x ∈ I.domSet d x.val) →
          ((fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hc_wf.1 _ (List.getElem_mem i.isLt)⟩) ∈
            c.relSet d ↔
           ∀ f ∈ cs, ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
             (fun i : Fin f.scope.length => σ ⟨f.scope[i.val], hfc _ (List.getElem_mem i.isLt)⟩) ∈
               f.relSet d)) ∧
        (cs = [] ↔ c.domRelSet d I = Set.univ)) ∧
      (∀ (I : MultiSortedCSP), I.WellFormed d →
          ∀ (hpoly : I.HasPolymorphism d w) (c : MultiConstraint)
            (hc_wf : c.WellFormed d I.numVars),
          c.scope.Nodup → c.scope.length ≤ r_max → IsPolymorphism w (c.relSet d) →
          IdemAlg.IsCriticalRel (c.scopeAlg d I w hw_idem hpoly hc_wf.1) (c.domRelSet d I) →
        let cStar := uniqueCoverConstraint d r_max t I.domains c
        cStar.scope = c.scope ∧
        cStar.WellFormed d I.numVars ∧
        IsPolymorphism w (cStar.relSet d) ∧
        (∀ tup ∈ cStar.relSet d, ∀ i : Fin cStar.scope.length,
          tup i ∈ I.domSet d cStar.scope[i.val]) ∧
        (∀ tup : Fin c.scope.length → Fin d,
          tup ∈ cStar.relSet d ↔
            ∃ ht : ∀ i, tup i ∈ I.domSet d c.scope[i.val],
              (fun i => ⟨tup i, ht i⟩) ∈ c.uniqueCover d I w hw_idem hpoly hc_wf.1) ∧
        c.domRelSet d I ⊂ ({ cStar with scope := c.scope } : MultiConstraint).domRelSet d I) := by
  obtain ⟨critTbl, hcrit⟩ := exists_critDecompTable r_max w hw_idem
  obtain ⟨covTbl, hcov⟩ := exists_uniqueCoverTable r_max w hw_idem
  exact ⟨critTbl, covTbl, hcrit, hcov⟩

/-- Single-constraint specification of `dedupScopeConstraint`. -/
theorem dedupScopeConstraint_spec {d n : ℕ} {c : MultiConstraint} (hc : c.WellFormed d n) :
    (dedupScopeConstraint c).scope.Nodup ∧
    (dedupScopeConstraint c).scope.length ≤ c.scope.length ∧
    (dedupScopeConstraint c).WellFormed d n ∧
    (∀ σ : Fin n → Fin d,
      ((∃ hsc : ∀ i : Fin (dedupScopeConstraint c).scope.length,
          (dedupScopeConstraint c).scope[i.val] < n,
          (fun i : Fin (dedupScopeConstraint c).scope.length =>
            σ ⟨(dedupScopeConstraint c).scope[i.val], hsc i⟩) ∈ (dedupScopeConstraint c).relSet d) ↔
       (∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < n,
          (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hsc i⟩) ∈ c.relSet d))) ∧
    (∀ {J : Type*} {w : (J → Fin d) → Fin d},
      IsPolymorphism w (c.relSet d) → IsPolymorphism w ((dedupScopeConstraint c).relSet d)) := by
  let sc := c.scope.eraseDups
  have hnodup : sc.Nodup := List.nodup_eraseDups
  have hmem_sc (x : ℕ) : x ∈ sc ↔ x ∈ c.scope := List.mem_eraseDups
  have hlen : sc.length ≤ c.scope.length := List.eraseDups_sublist.length_le
  have hsc_lt : ∀ x ∈ sc, x < n := fun x hx => hc.1 x ((hmem_sc x).mp hx)
  have hidx_c (k : ℕ) (hk : k < sc.length) : c.scope.idxOf sc[k] < c.scope.length :=
    List.idxOf_lt_length_of_mem ((hmem_sc _).mp (List.getElem_mem hk))
  have hproj_len (t : List ℕ) : (sc.map c.scope.idxOf |>.map (t.getD · 0)).length = sc.length := by
    simp only [List.length_map]
  have hwf : (dedupScopeConstraint c).WellFormed d n := by
    refine ⟨hsc_lt, fun u hu => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    obtain ⟨htlen, htbd⟩ := hc.2 t (List.mem_filter.mp ht).1
    refine ⟨hproj_len t, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    rw [List.getD_eq_getElem _ _ (htlen.symm ▸ List.idxOf_lt_length_of_mem ((hmem_sc x).mp hx))]
    exact htbd _ (List.getElem_mem _)
  let p : Fin c.scope.length → Fin sc.length := fun i =>
    ⟨sc.idxOf c.scope[i.val],
      List.idxOf_lt_length_of_mem ((hmem_sc _).mpr (List.getElem_mem i.isLt))⟩
  have hp_sc (i : Fin c.scope.length) : sc[(p i).val] = c.scope[i.val] := List.getElem_idxOf _
  have hrel (u : Fin sc.length → Fin d) :
      u ∈ (dedupScopeConstraint c).relSet d ↔ u ∘ p ∈ c.relSet d := by
    constructor
    · intro hu
      obtain ⟨t, ht, heq⟩ := List.mem_map.mp hu
      obtain ⟨htc, hfilt⟩ := List.mem_filter.mp ht
      obtain ⟨htlen, _⟩ := hc.2 t htc
      have hofFn : List.ofFn (fun i : Fin c.scope.length => ((u ∘ p) i).val) = t := by
        refine List.ext_getElem (List.length_ofFn.trans htlen.symm) fun i _ hi₂ => ?_
        have hi : i < c.scope.length := htlen ▸ hi₂
        have hk := (p ⟨i, hi⟩).isLt
        have hidx_lt := hidx_c _ hk
        have hget := congrArg (fun l : List ℕ => l.getD (p ⟨i, hi⟩).val 0) heq
        rw [List.getD_eq_getElem _ _ ((hproj_len t).symm ▸ hk),
          List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ hk)] at hget
        simp only [List.getElem_map, List.getElem_ofFn] at hget
        rw [List.getD_eq_getElem t 0 (htlen.symm ▸ hidx_lt)] at hget
        have h2 := List.all_eq_true.mp (List.all_eq_true.mp hfilt _
          (List.mem_range.mpr hidx_lt)) i (List.mem_range.mpr hi)
        rw [List.getD_eq_getElem c.scope 0 hidx_lt, List.getD_eq_getElem c.scope 0 hi,
          List.getD_eq_getElem t 0 (htlen.symm ▸ hidx_lt),
          List.getD_eq_getElem t 0 (htlen.symm ▸ hi)] at h2
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at h2
        rw [List.getElem_ofFn]
        exact hget.symm.trans (h2.resolve_left (not_not.mpr
          ((List.getElem_idxOf hidx_lt).trans (hp_sc ⟨i, hi⟩))))
      rw [MultiConstraint.relSet, Set.mem_ofPred_eq, hofFn]
      exact htc
    · intro hu
      let t : List ℕ := List.ofFn (fun i : Fin c.scope.length => (u (p i)).val)
      have ht_get (i : ℕ) (hi : i < c.scope.length) : t.getD i 0 = (u (p ⟨i, hi⟩)).val := by
        rw [List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ hi)]
        exact List.getElem_ofFn _
      refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨hu, ?_⟩, ?_⟩
      · refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
        have hi' := List.mem_range.mp hi
        have hj' := List.mem_range.mp hj
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
          List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj', ht_get i hi', ht_get j hj']
        exact if hij : c.scope[i] = c.scope[j] then
          Or.inr (congrArg (fun k => (u k).val) (Fin.ext (by simp only [p, hij])))
        else Or.inl hij
      · refine List.ext_getElem ((hproj_len t).trans List.length_ofFn.symm) fun k hk₁ _ => ?_
        have hk : k < sc.length := hproj_len t ▸ hk₁
        have hidx_lt := hidx_c k hk
        simp only [List.getElem_map, List.getElem_ofFn]
        have hpk : p ⟨c.scope.idxOf sc[k], hidx_lt⟩ = ⟨k, hk⟩ :=
          Fin.ext (hnodup.getElem_inj_iff.mp
            ((hp_sc ⟨c.scope.idxOf sc[k], hidx_lt⟩).trans (List.getElem_idxOf hidx_lt)))
        rw [ht_get _ hidx_lt, hpk]
        rfl
  refine ⟨hnodup, hlen, hwf, fun σ => ?_, fun hw => ?_⟩
  · have hsc_c (i : Fin c.scope.length) : c.scope[i.val] < n := hc.1 _ (List.getElem_mem i.isLt)
    have hsc_sc (i : Fin sc.length) : sc[i.val] < n := hsc_lt _ (List.getElem_mem i.isLt)
    have hcomp (hsc' : ∀ i : Fin sc.length, sc[i.val] < n)
        (hsc'' : ∀ i : Fin c.scope.length, c.scope[i.val] < n) :
        (fun i : Fin sc.length => σ ⟨sc[i.val], hsc' i⟩) ∘ p =
          fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hsc'' i⟩ :=
      funext fun i => congrArg σ (Fin.ext (hp_sc i))
    exact ⟨fun ⟨hsc', hmem⟩ => ⟨hsc_c, hcomp hsc' hsc_c ▸ (hrel _).mp hmem⟩,
      fun ⟨hsc', hmem⟩ => ⟨hsc_sc, (hrel _).mpr ((hcomp hsc_sc hsc').symm ▸ hmem)⟩⟩
  · have hset : (dedupScopeConstraint c).relSet d =
        {u : Fin sc.length → Fin d | u ∘ p ∈ c.relSet d} := Set.ext hrel
    rw [hset]
    exact hw.substitute p

public section

/-! ### Public cross-module template and scope-deduplication theorems -/

/-- Existence of valid precomputed finite `TemplateTables` for any special-WNU polymorphism `w` on
`Fin d` and arity bound `r_max`. -/
theorem exists_validTemplateTables {d m : ℕ} [NeZero m] (r_max : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m)) :
    ∃ tables : TemplateTables, ValidTemplateTables r_max w hw_idem tables := by
  obtain ⟨subTbl, hsub⟩ := exists_subgenWTable w hw_idem
  obtain ⟨baTbl, pcTbl, linTbl, hba, hpc, hlin⟩ := exists_domTables w hw_idem hspec
  obtain ⟨critTbl, covTbl, hcrit, hcov⟩ := exists_constraintTables r_max w hw_idem
  exact ⟨⟨subTbl, baTbl, pcTbl, linTbl, critTbl, covTbl⟩,
    hsub, hba, hpc, hlin, hcrit, hcov⟩

/-- Semantic specification of `dedupScopeCSP`: preserves well-formedness, `numVars`, `domains`,
exact `solutionSet d`, scope arity bound `≤ r_max`, and arbitrary-arity polymorphisms while
guaranteeing `c.scope.Nodup` for every constraint. -/
theorem dedupScopeCSP_spec {d r_max : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (har : ∀ c ∈ I.constraints, c.scope.length ≤ r_max) :
    (dedupScopeCSP I).numVars = I.numVars ∧
    (dedupScopeCSP I).domains = I.domains ∧
    (dedupScopeCSP I).WellFormed d ∧
    (∀ c ∈ (dedupScopeCSP I).constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
    (dedupScopeCSP I).solutionSet d = I.solutionSet d ∧
    (∀ {J : Type*} {w : (J → Fin d) → Fin d},
      I.HasPolymorphism d w → (dedupScopeCSP I).HasPolymorphism d w) := by
  have hspec (c : MultiConstraint) (hc : c ∈ I.constraints) :=
    dedupScopeConstraint_spec (hwf.2.2 c hc)
  refine ⟨rfl, rfl, ⟨hwf.1, hwf.2.1, ?_⟩, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (hspec c₀ hc₀).2.2.1
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact ⟨(hspec c₀ hc₀).1, (hspec c₀ hc₀).2.1.trans (har c₀ hc₀)⟩
  · ext σ
    simp only [MultiSortedCSP.solutionSet, MultiSortedCSP.domSet, dedupScopeCSP,
      Set.mem_ofPred_eq, List.mem_map]
    refine and_congr_right fun _ => ⟨fun h c₀ hc₀ => ?_, fun h c hc => ?_⟩
    · exact ((hspec c₀ hc₀).2.2.2.1 σ).mp (h (dedupScopeConstraint c₀) ⟨c₀, hc₀, rfl⟩)
    · obtain ⟨c₀, hc₀, rfl⟩ := hc
      exact ((hspec c₀ hc₀).2.2.2.1 σ).mpr (h c₀ hc₀)
  · intro _ w hw
    refine ⟨hw.1, fun c hc => ?_⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (hspec c₀ hc₀).2.2.2.2 (hw.2 c₀ hc₀)

/-- Uniform multi-tape polynomial-time certificate for `dedupScopeCSP`. -/
theorem computableInPolyTime_dedupScopeCSP :
    ComputableInPolyTime dedupScopeCSP encMultiSortedCSP encMultiSortedCSP := by
  have hsc : ComputableInPolyTime (fun c : MultiConstraint => c.scope.eraseDups)
      encMultiConstraint (encList encUnary) :=
    ComputableInPolyTime.eraseDupsByWithInput (encA := encUnary)
      (list := fun c : MultiConstraint => c.scope) (r := fun _ a b => a == b)
      (by polytime) (by polytime)
  have hdedup : ComputableInPolyTime dedupScopeConstraint
      encMultiConstraint encMultiConstraint := by
    polytime [dedupScopeConstraint]
  polytime [dedupScopeCSP]

/-- Executable `defectCard d r_max I c` equals `Deficit.miss d I c` for well-formed bounded-arity
constraints. -/
theorem defectCard_eq_miss {d r_max : ℕ} {I : MultiSortedCSP} {c : MultiConstraint}
    (hwf : I.WellFormed d) (hc : c.WellFormed d I.numVars) (hlen : c.scope.length ≤ r_max) :
    defectCard d r_max I c = Deficit.miss d I c := by
  let scopeDoms := c.scope.map fun x => canonDom d (I.domains.getD x [])
  let filtered := (allTuplesBounded r_max scopeDoms).filter fun t => !c.tuples.any (· == t)
  have hsd_len : scopeDoms.length = c.scope.length := List.length_map _
  have hdom_lt (i : Fin c.scope.length) {v : ℕ} (hv : v ∈ I.domains.getD c.scope[i.val] []) :
      v < d := by
    have hx : c.scope[i.val] < I.domains.length := hwf.1.symm ▸ hc.1 _ (List.getElem_mem i.isLt)
    rw [List.getD_eq_getElem _ _ hx] at hv
    exact hwf.2.1 _ (List.getElem_mem hx) _ hv
  have hmem_canon (i : Fin c.scope.length) (v : ℕ) :
      v ∈ canonDom d (I.domains.getD c.scope[i.val] []) ↔
        v ∈ I.domains.getD c.scope[i.val] [] := by
    simp only [mem_canonDom, and_iff_right_iff_imp]
    exact hdom_lt i
  have hall_nd : (allTuplesBounded r_max scopeDoms).Nodup :=
    nodup_allTuplesBounded (hsd_len.le.trans hlen) fun _ hdom => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hdom
      exact List.nodup_range.filter _
  let f : (∀ i : Fin c.scope.length, I.domSet d c.scope[i.val]) → List ℕ :=
    fun t => List.ofFn fun i => (t i).val.val
  have hf_inj : Function.Injective f := fun _ _ h =>
    funext fun i => Subtype.ext (Fin.ext (congrFun (List.ofFn_inj.mp h) i))
  have himg : f '' (c.domRelSet d I)ᶜ = (filtered.toFinset : Set (List ℕ)) := by
    ext l
    simp only [Set.mem_image, Set.mem_compl_iff, MultiConstraint.domRelSet, MultiConstraint.relSet,
      Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, filtered, List.mem_filter,
      Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
      mem_allTuplesBounded_iff (hsd_len.le.trans hlen)]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨by rw [List.length_ofFn, hsd_len], fun i => ?_⟩,
        fun u hu heq => ht (by rwa [heq] at hu)⟩
      have hi : i.val < c.scope.length := hsd_len ▸ i.isLt
      simp only [f, List.getElem_ofFn, scopeDoms, List.getElem_map]
      exact (hmem_canon ⟨i.val, hi⟩ _).mpr (t ⟨i.val, hi⟩).property
    · rintro ⟨⟨hll, hget⟩, hnot⟩
      have hlen_l : l.length = c.scope.length := hll.trans hsd_len
      have hdom (i : Fin c.scope.length) := by
        have h := hget ⟨i.val, hsd_len.symm ▸ i.isLt⟩
        simp only [scopeDoms, List.getElem_map] at h
        exact (hmem_canon i _).mp h
      let t : ∀ i : Fin c.scope.length, I.domSet d c.scope[i.val] :=
        fun i => ⟨⟨l[i.val]'(hlen_l.symm ▸ i.isLt), hdom_lt i (hdom i)⟩, hdom i⟩
      have hof : f t = l :=
        List.ext_getElem (List.length_ofFn.trans hlen_l.symm) fun _ _ _ => List.getElem_ofFn _
      exact ⟨t, fun hmem => hnot (f t) hmem hof, hof⟩
  rw [defectCard, Deficit.miss, ← List.toFinset_card_of_nodup (hall_nd.filter _),
    ← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ hf_inj]

/-- Executable `isAllFull d r_max I = true` is equivalent to `Deficit.Bound d 0 I` on well-formed
bounded-arity instances. -/
theorem isAllFull_eq_true_iff {d r_max : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (har : ∀ c ∈ I.constraints, c.scope.length ≤ r_max) :
    isAllFull d r_max I = true ↔ Deficit.Bound d 0 I := by
  simp only [isAllFull, Deficit.Bound, List.all_eq_true, decide_eq_true_eq, Nat.le_zero]
  exact forall_congr' fun c => imp_congr_right fun hc => by
    rw [defectCard_eq_miss hwf (hwf.2.2 c hc) (har c hc)]

/-! ### Canonical domain and CSP-level table-application lemmas -/

/-- Length of `canonDom d l` equals the cardinality of `domListSet d l`. -/
theorem length_canonDom (d : ℕ) (l : List ℕ) : (canonDom d l).length = (domListSet d l).ncard := by
  have hndc : (canonDom d l).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hndc, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective (domListSet d l) Fin.val_injective]
  refine congrArg Set.ncard (Set.ext fun v => ?_)
  simp only [Finset.mem_coe, List.mem_toFinset, mem_canonDom, Set.mem_image, domListSet,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨hv, hl⟩ => ⟨⟨v, hv⟩, hl, rfl⟩, fun ⟨a, ha, hv⟩ => hv ▸ ⟨a.isLt, ha⟩⟩

/-- Filtering a canonical domain list preserves canonical form. -/
theorem canonDom_filter_canonDom (d : ℕ) (l : List ℕ) (p : ℕ → Bool) :
    canonDom d ((canonDom d l).filter p) = (canonDom d l).filter p := by
  simp only [canonDom, List.filter_filter]
  refine List.filter_congr fun a ha => Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    exists_eq_right, List.mem_range.mp ha, true_and]

/-- CSP-level specification of `critDecomposeCSP d r_max tables I` on a well-formed, 1-consistent,
duplicate-free, bounded-arity `w`-invariant instance. -/
theorem critDecomposeCSP_spec {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a} {I : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (hnd : ∀ c ∈ I.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (h1c : I.Is1Consistent d) :
    let K_crit := critDecomposeCSP d r_max tables I
    K_crit.WellFormed d ∧
    K_crit.HasPolymorphism d w ∧
    K_crit.IsWeakeningOf d I ∧
    K_crit.Is1Consistent d ∧
    K_crit.solutionSet d = I.solutionSet d ∧
    (∀ f ∈ K_crit.constraints, f.scope.Nodup ∧ f.scope.length ≤ r_max ∧
      ∀ hfc : ∀ x ∈ f.scope, x < I.numVars,
        IdemAlg.IsCriticalRel (f.scopeAlg d I w hw_idem hpoly hfc) (f.domRelSet d I)) := by
  intro K_crit
  have hcd (c : MultiConstraint) (hc : c ∈ I.constraints) :=
    htab.critDecomp_spec I hwf hpoly c (hwf.2.2 c hc) (hnd c hc).1 (hnd c hc).2
      (hpoly.2 c hc) (fun t ht => (h1c.1 c hc t ht).1)
      fun i a =>
        let ⟨t, ht, hti⟩ := h1c.2 c hc i a.val a.property
        ⟨fun j => ⟨t j, (h1c.1 c hc t ht).1 j⟩, ht, Subtype.ext hti⟩
  have hsrc {f : MultiConstraint} (hf : f ∈ K_crit.constraints) :=
    List.mem_flatMap.mp (List.mem_eraseDups.mp hf)
  refine ⟨⟨hwf.1, hwf.2.1, fun f hf => let ⟨c, hc, hfc⟩ := hsrc hf; ((hcd c hc).1 f hfc).2.2.1⟩,
    ⟨hpoly.1, fun f hf => let ⟨c, hc, hfc⟩ := hsrc hf; ((hcd c hc).1 f hfc).2.2.2.1⟩,
    ⟨rfl, rfl, fun f hf => let ⟨c, hc, hfc⟩ := hsrc hf; ⟨c, hc, ((hcd c hc).1 f hfc).2.2.2.2.2.1⟩⟩,
    ⟨fun f hf t ht => ?_, fun f hf i a ha => ?_⟩, ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc, hfc⟩ := hsrc hf
    obtain ⟨hfn, _, _, _, hfdom, _⟩ := (hcd c hc).1 f hfc
    exact ⟨hfdom t ht, fun i j hij => congrArg t (Fin.ext (hfn.getElem_inj_iff.mp hij))⟩
  · obtain ⟨c, hc, hfc⟩ := hsrc hf
    obtain ⟨_, _, _, _, _, ⟨idx, hsc, hrel⟩, _⟩ := (hcd c hc).1 f hfc
    obtain ⟨t, ht, hti⟩ := h1c.2 c hc (idx i) a (hsc i ▸ ha)
    exact ⟨t ∘ idx, hrel t ht, hti⟩
  · ext σ
    refine ⟨fun ⟨hdom, hcs⟩ => ⟨hdom, fun c hc =>
        ⟨fun i => (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt),
          ((hcd c hc).2.1 σ hdom).mpr fun f hfc _ =>
            (hcs f (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨c, hc, hfc⟩))).2⟩⟩,
      fun ⟨hdom, hcs⟩ => ⟨hdom, fun f hf => by
        obtain ⟨c, hc, hfc⟩ := hsrc hf
        have hfw := ((hcd c hc).1 f hfc).2.2.1
        exact ⟨fun i => hfw.1 _ (List.getElem_mem i.isLt),
          ((hcd c hc).2.1 σ hdom).mp (hcs c hc).2 f hfc hfw.1⟩⟩⟩
  · obtain ⟨c, hc, hfc⟩ := hsrc hf
    obtain ⟨hfn, hfl, _, _, _, _, hfcr⟩ := (hcd c hc).1 f hfc
    exact ⟨hfn, hfl.trans (hnd c hc).2, hfcr⟩

/-- CSP-level specification of `uniqueCoverCSP d r_max tables K_crit` on a well-formed,
duplicate-free, bounded-arity, critical `w`-invariant instance. -/
theorem uniqueCoverCSP_spec {d m r_max : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a} {K_crit : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hwfC : K_crit.WellFormed d) (hpolyC : K_crit.HasPolymorphism d w)
    (hcrit : ∀ f ∈ K_crit.constraints, f.scope.Nodup ∧ f.scope.length ≤ r_max ∧
      ∀ hfc : ∀ x ∈ f.scope, x < K_crit.numVars,
        IdemAlg.IsCriticalRel (f.scopeAlg d K_crit w hw_idem hpolyC hfc) (f.domRelSet d K_crit)) :
    let K_star := uniqueCoverCSP d r_max tables K_crit
    K_star.WellFormed d ∧
    K_star.HasPolymorphism d w ∧
    (∀ b ∈ K_star.constraints, b.scope.Nodup ∧ b.scope.length ≤ r_max) ∧
    (∀ b ∈ K_star.constraints, ∃ a ∈ K_crit.constraints, ∃ _ : b.scope = a.scope,
      a.domRelSet d K_crit ⊂ ({ b with scope := a.scope } : MultiConstraint).domRelSet d K_crit) ∧
    K_star.solutionSet d = K_crit.allCoversSolutionSet d w hw_idem hwfC hpolyC := by
  intro K_star
  have huc (f : MultiConstraint) (hf : f ∈ K_crit.constraints) :=
    htab.uniqueCover_spec K_crit hwfC hpolyC f (hwfC.2.2 f hf) (hcrit f hf).1 (hcrit f hf).2.1
      (hpolyC.2 f hf) ((hcrit f hf).2.2 (hwfC.2.2 f hf).1)
  have huc_mem {f : MultiConstraint} (hf : f ∈ K_crit.constraints)
      (σ : Fin K_crit.numVars → Fin d) (hdom : ∀ x, σ x ∈ K_crit.domSet d x.val) :
      (∃ hsc : ∀ i : Fin (uniqueCoverConstraint d r_max tables K_crit.domains f).scope.length,
          (uniqueCoverConstraint d r_max tables K_crit.domains f).scope[i.val] < K_crit.numVars,
        (fun i => σ ⟨_, hsc i⟩) ∈
          (uniqueCoverConstraint d r_max tables K_crit.domains f).relSet d) ↔
      (fun i : Fin f.scope.length =>
        ⟨σ ⟨f.scope[i.val], (hwfC.2.2 f hf).1 _ (List.getElem_mem i.isLt)⟩, hdom _⟩) ∈
        f.uniqueCover d K_crit w hw_idem hpolyC (hwfC.2.2 f hf).1 := by
    have hiff := (huc f hf).2.2.2.2.1
    exact ⟨fun ⟨_, hm⟩ => ((hiff _).mp hm).2,
      fun hm => ⟨fun i => (hwfC.2.2 f hf).1 _ (List.getElem_mem i.isLt),
        (hiff _).mpr ⟨fun _ => hdom _, hm⟩⟩⟩
  refine ⟨⟨hwfC.1, hwfC.2.1,
      fun b hb => let ⟨f, hf, hfe⟩ := List.mem_map.mp hb; hfe ▸ (huc f hf).2.1⟩,
    ⟨hpolyC.1, fun b hb => let ⟨f, hf, hfe⟩ := List.mem_map.mp hb; hfe ▸ (huc f hf).2.2.1⟩,
    fun b hb => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
      exact ⟨(hcrit f hf).1, (hcrit f hf).2.1⟩,
    fun b hb => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
      exact ⟨f, hf, rfl, (huc f hf).2.2.2.2.2⟩,
    Set.ext fun σ => ⟨fun ⟨hdom, hcs⟩ => ⟨hdom, fun k =>
        (huc_mem (List.getElem_mem k.isLt) σ hdom).mp
          (hcs _ (List.mem_map_of_mem (List.getElem_mem k.isLt)))⟩,
      fun ⟨hdom, hcs⟩ => ⟨hdom, fun b hb => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        exact (huc_mem hf σ hdom).mpr (hcs ⟨k, hk⟩)⟩⟩⟩

end

end Cslib.Complexity.FinCSP.ZhukSolver
