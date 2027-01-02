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
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.LinearCore
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Template

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.ArcClosure

/-!
# Base Case and Outer Domain-Shrink Loop Correctness (Steps 1–3)

Internal correctness module for the finite-domain CSP Zhuk solver establishing:
1. `SolverOracleSpec`: uniform contract for lower-rank recursive oracles `recM` and `recH`.
2. Base-case exactness (`baseCase_computeLinearImage_spec`) when `!K.isLocallyNonempty`, `M ≤ 1`,
   `H = 0`, or `isAllFull d r_max K = true`.
3. `outerLoop_spec`: correctness of the `K.numVars * d + 1`-round outer shrink loop combining
   cycle-consistency closure, `makeIrreducible` (via
   `Irreducible.isIrreducible_of_subgen_shrunkProjSAT`),
   Types 1–2 binary-absorbing/central reductions (`Soundness.proj_preserved_of_binAbs_or_center`),
   Type 3 polynomially complete quotient reductions (`Soundness.proj_preserved_of_pc_quotient`),
   and Step 3 `K*` Condition 3 pins (`Deficit.step3`).

## Main definitions

* `Cslib.Complexity.FinCSP.ZhukSolver.SolverOracleSpec`: semantic contract for recursive quotient
  image oracles at rank `(M, H)`.
* `Cslib.Complexity.FinCSP.ZhukSolver.OuterFixedPoint`: post-condition satisfied by a non-full
  fixed point `K_fin` of `outerLoop` entering Step 4 (`LinearLoop`).

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.baseCase_computeLinearImage_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.outerLoop_spec`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.Logic Cslib.Logic.Polymorphism

public section

/-! ### Recursive oracle contract and outer fixed-point post-condition -/

/-- Uniform semantic contract for a lower-rank recursive quotient-image oracle at rank `(M, H)`. -/
@[expose] def SolverOracleSpec {m : ℕ} (d r_max M H : ℕ) (w : (Fin m → Fin d) → Fin d)
    (oracle : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset) : Prop :=
  ∀ (K : MultiSortedCSP) (q : MultiLinearQuot),
    K.WellFormed d →
    (∀ c ∈ K.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) →
    K.HasPolymorphism d w →
    MaxDomCard d M K →
    Deficit.Bound d H K →
    IsValidLinearQuot d K w q →
    MultiPrimeCoset.optToSet (coordModuli q) (oracle K q) =
      evalMultiLinear d K q '' K.solutionSet d ∧
    ∀ C, oracle K q = some C → C.WellFormed (coordModuli q) ∧ cosetEntriesLt d C

/-- Post-condition satisfied by a non-full fixed point `K_fin` produced by `outerLoop`:
well-formed, cycle-consistent, locally nonempty, irreducible, duplicate-free bounded-arity,
`w`-invariant, every nontrivial domain is Type 4 (BAF + CF + no proper PC quotient), and its
critical decomposition `K_crit` satisfies Condition 3 (all-covers subdirectness). -/
structure OuterFixedPoint {d m : ℕ} [NeZero m] (r_max M H : ℕ) (tables : TemplateTables)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (K K_fin : MultiSortedCSP) (q : MultiLinearQuot) : Prop where
  /-- Same variable count as `K`. -/
  numVars_eq : K_fin.numVars = K.numVars
  /-- Variable domains are subsets of `K`'s domains. -/
  dom_sub : ∀ x, K_fin.domSet d x ⊆ K.domSet d x
  /-- Well-formedness of `K_fin`. -/
  wf : K_fin.WellFormed d
  /-- Duplicate-free bounded-arity constraints. -/
  nodup_ar : ∀ c ∈ K_fin.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max
  /-- Polymorphism preservation. -/
  poly : K_fin.HasPolymorphism d w
  /-- Local nonemptiness. -/
  loc : K_fin.isLocallyNonempty = true
  /-- Cycle-consistency. -/
  cc : K_fin.IsCycleConsistent d
  /-- Semantic irreducibility. -/
  irred : K_fin.IsIrreducible d
  /-- Domain-cardinality bound `M`. -/
  maxDom : MaxDomCard d M K_fin
  /-- Deficit bound `H`. -/
  deficit : Deficit.Bound d H K_fin
  /-- Every nontrivial domain is Type 4 (BAF, CF, and admits no proper PC quotient). -/
  type4 : ∀ x : Fin K_fin.numVars, (K_fin.domSet d x.val).Nontrivial →
    (K_fin.domWNUAlg d w hw_idem poly x).IsBinAbsFree ∧
    (K_fin.domWNUAlg d w hw_idem poly x).IsCentralFree ∧
    ∀ (θ : SetRel (K_fin.domSet d x.val) (K_fin.domSet d x.val))
      (hθ : (K_fin.domWNUAlg d w hw_idem poly x).IsCong θ),
      θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete
  /-- Condition 3: every domain value of `K_fin` extends to an all-covers solution of
  `critDecomposeCSP d r_max tables K_fin`. -/
  cond3 :
    let K_crit := critDecomposeCSP d r_max tables K_fin
    ∃ (hwfC : K_crit.WellFormed d) (hpolyC : K_crit.HasPolymorphism d w),
      K_crit.numVars = K_fin.numVars ∧
      K_crit.domains = K_fin.domains ∧
      K_crit.IsWeakeningOf d K_fin ∧
      K_crit.solutionSet d = K_fin.solutionSet d ∧
      K_crit.IsCycleConsistent d ∧
      K_crit.IsIrreducible d ∧
      (∀ c ∈ K_crit.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
      (∀ (x : Fin K_crit.numVars) (a : K_crit.domSet d x.val),
        ∃ σ ∈ K_crit.allCoversSolutionSet d w hw_idem hwfC hpolyC, σ x = a.val)
  /-- Exact `q`-projection image preservation from `K` to `K_fin`. -/
  proj_eq :
    evalMultiLinear d K_fin q '' K_fin.solutionSet d =
      evalMultiLinear d K q '' K.solutionSet d

end

/-! ### Internal decomposition lemmas -/

/-- Sum of variable domain cardinalities across `K`, used as the strict descent measure of
`outerLoop`. -/
noncomputable def totalDomCard (d : ℕ) (K : MultiSortedCSP) : ℕ :=
  ∑ x : Fin K.numVars, (K.domSet d x.val).ncard

/-- On the empty quotient `[]`, a valid `SolverOracleSpec` oracle returns `some` iff `J` is
satisfiable. -/
theorem SolverOracleSpec.isSome_nil_iff {d m r_max M H : ℕ} {w : (Fin m → Fin d) → Fin d}
    {oracle : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (horacle : SolverOracleSpec d r_max M H w oracle) {J : MultiSortedCSP}
    (hwf : J.WellFormed d) (hnd : ∀ c ∈ J.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : J.HasPolymorphism d w) (hM : MaxDomCard d M J) (hH : Deficit.Bound d H J) :
    (oracle J []).isSome = true ↔ (J.solutionSet d).Nonempty := by
  obtain ⟨heq, hsome⟩ := horacle J [] hwf hnd hpoly hM hH (fun _ h => nomatch h)
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨C, hC⟩ => ?_, fun ⟨σ, hσ⟩ => ?_⟩
  · have hwit := MultiPrimeCoset.witnessAssignment_mem (hsome C hC).1
    rw [hC, MultiPrimeCoset.optToSet] at heq
    obtain ⟨σ, hσ, _⟩ := heq ▸ hwit
    exact ⟨σ, hσ⟩
  · have hmem : evalMultiLinear d J [] σ ∈
        MultiPrimeCoset.optToSet (coordModuli []) (oracle J []) := heq ▸ ⟨σ, hσ, rfl⟩
    cases hr : oracle J [] with
    | none => simp only [hr, MultiPrimeCoset.optToSet, Set.mem_empty_iff_false] at hmem
    | some C => exact ⟨C, rfl⟩

/-- Per-variable oracle equivalence for `makeIrreducible`: `recM (K₁.shrunkSubinstance d x a) []`
succeeds iff the shrunk subinstance is satisfiable. -/
theorem makeIrreducible_rec_isSome_iff {d m r_max M : ℕ}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K₁ : MultiSortedCSP}
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : K₁.WellFormed d) (hnd : ∀ c ∈ K₁.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : K₁.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) K₁)
    {x a : ℕ} (hx : x < K₁.numVars) (ha : a ∈ canonDom d (K₁.domains.getD x [])) :
    (recM (K₁.shrunkSubinstance d x a) []).isSome = true ↔
      ((K₁.shrunkSubinstance d x a).solutionSet d).Nonempty := by
  obtain ⟨ha_lt, ha_dom⟩ := mem_canonDom.mp ha
  obtain ⟨hJwf, _, _, hJlt, _, _, _, hJpoly⟩ :=
    MultiSortedCSP.shrunkSubinstance_spec.{0} d K₁ hwf hx (a := ⟨a, ha_lt⟩) ha_dom
  have hJnd : ∀ c' ∈ (K₁.shrunkSubinstance d x a).constraints,
      c'.scope.Nodup ∧ c'.scope.length ≤ r_max :=
    MultiSortedCSP.shrunkSubinstance_nodup_and_length hnd x a
  exact hrecM.isSome_nil_iff hJwf hJnd (hJpoly hw_idem hpoly)
    (fun i => Nat.lt_succ_iff.mp <| lt_of_lt_of_le (hJlt i) <|
      hM ⟨_, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).1⟩)
    (Deficit.initial_any fun c' hc' => (hJnd c' hc').2)

/-- `makeIrreducible` step correctness: shrinking to `Subgen_w` of passing shrunk-projection
values preserves `solutionSet d` identically, and when no domain shrinks `K₁.IsIrreducible d`
holds via `MultiSortedCSP.isIrreducible_of_subgen_shrunkProjSAT`. -/
theorem makeIrreducible_step_spec {d m r_max M : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K₁ : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hwf : K₁.WellFormed d) (hnd : ∀ c ∈ K₁.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : K₁.HasPolymorphism d w) (hM : MaxDomCard d (M + 2) K₁) :
    let irredDoms := (List.range K₁.numVars).map fun x =>
      let dom := canonDom d (K₁.domains.getD x [])
      if 2 ≤ dom.length then
        let passing := dom.filter fun a => (recM (K₁.shrunkSubinstance d x a) []).isSome
        lookupSubgenW tables passing
      else dom
    let K' : MultiSortedCSP := { K₁ with domains := irredDoms }
    K'.WellFormed d ∧ K'.HasPolymorphism d w ∧
    (∀ x, K'.domSet d x ⊆ K₁.domSet d x) ∧
    K'.solutionSet d = K₁.solutionSet d ∧
    ((∀ x < K₁.numVars,
        ¬ (irredDoms.getD x []).length < (canonDom d (K₁.domains.getD x [])).length) →
      K₁.IsIrreducible d) := by
  intro irredDoms K'
  have hget_lt {x : ℕ} (hx : x < K₁.numVars) : irredDoms.getD x [] =
      let dom := canonDom d (K₁.domains.getD x [])
      if 2 ≤ dom.length then
        lookupSubgenW tables (dom.filter fun a => (recM (K₁.shrunkSubinstance d x a) []).isSome)
      else dom := by
    simp only [irredDoms, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hx, Option.map_some, Option.getD_some]
  have hrec_iff {x a : ℕ} :=
    makeIrreducible_rec_isSome_iff hw_idem hrecM hwf hnd hpoly hM (x := x) (a := a)
  have hsub_dom {x : ℕ} (hx : x < K₁.numVars) :
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (K₁.domSet d x) :=
    fun n f a ha => match n, f with | _, ⟨rfl⟩ => hpoly.1 x hx a ha
  have hvar {x : ℕ} (hx : x < K₁.numVars) :
      irredDoms.getD x [] = canonDom d (irredDoms.getD x []) ∧
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (K'.domSet d x) ∧ K'.domSet d x ⊆ K₁.domSet d x ∧
      (∀ a ∈ K₁.domSet d x, ((K₁.shrunkSubinstance d x a.val).solutionSet d).Nonempty →
        a ∈ K'.domSet d x) ∧
      (∀ S : Set (Fin d), (IdemAlg.wnuAlg m w hw_idem).IsSubalg S →
        (∀ a ∈ K₁.domSet d x, ((K₁.shrunkSubinstance d x a.val).solutionSet d).Nonempty → a ∈ S) →
        (K₁.domSet d x).Nontrivial → K'.domSet d x ⊆ S) := by
    let passing := (canonDom d (K₁.domains.getD x [])).filter
      fun a => (recM (K₁.shrunkSubinstance d x a) []).isSome
    by_cases hge : 2 ≤ (canonDom d (K₁.domains.getD x [])).length
    · have hsp := (canonDom_filter_canonDom d _ _) ▸ htab.subgenW_spec passing
      have hir : irredDoms.getD x [] = lookupSubgenW tables passing := by
        simpa only [hge, ↓reduceIte] using hget_lt hx
      have hK'd : K'.domSet d x = (IdemAlg.wnuAlg m w hw_idem).Subgen (domListSet d passing) :=
        (congrArg (domListSet d) hir).trans hsp.2
      refine ⟨hir ▸ hsp.1, hK'd ▸ IdemAlg.isSubalg_subgen _ _,
        hK'd ▸ IdemAlg.subgen_subset (hsub_dom hx)
          fun _ ha => (mem_canonDom.mp (List.mem_filter.mp ha).1).2,
        fun a ha hsat => hK'd ▸ IdemAlg.mem_subgen (List.mem_filter.mpr
          ⟨mem_canonDom.mpr ⟨a.isLt, ha⟩, (hrec_iff hx (mem_canonDom.mpr ⟨a.isLt, ha⟩)).mpr hsat⟩),
        fun S hS hgen _ => hK'd ▸ IdemAlg.subgen_subset hS fun a ha =>
          hgen a (mem_canonDom.mp (List.mem_filter.mp ha).1).2
            ((hrec_iff hx (List.mem_filter.mp ha).1).mp (List.mem_filter.mp ha).2)⟩
    · have hir : irredDoms.getD x [] = canonDom d (K₁.domains.getD x []) := by
        simpa only [hge, ↓reduceIte] using hget_lt hx
      have hK'd : K'.domSet d x = K₁.domSet d x :=
        (congrArg (domListSet d) hir).trans (domListSet_canonDom _ _)
      refine ⟨by simpa only [hir, List.filter_true] using
          (canonDom_filter_canonDom d (K₁.domains.getD x []) fun _ => true).symm,
        hK'd ▸ hsub_dom hx, hK'd.le, fun _ ha _ => hK'd ▸ ha, fun _ _ _ hnt =>
          absurd (length_canonDom d _ ▸ Set.one_lt_ncard_iff_nontrivial.mpr hnt) hge⟩
  have hdom_sub (x : ℕ) : K'.domSet d x ⊆ K₁.domSet d x := by
    by_cases hx : x < K₁.numVars
    · exact (hvar hx).2.2.1
    · intro a ha
      have hle : irredDoms.length ≤ x := by
        simpa only [irredDoms, List.length_map, List.length_range] using Nat.le_of_not_lt hx
      change a.val ∈ irredDoms.getD x [] at ha
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none] at ha
      exact (List.not_mem_nil ha).elim
  refine ⟨⟨by simp only [K', irredDoms, List.length_map, List.length_range], fun _ hdom v hv => ?_,
      hwf.2.2⟩, ⟨fun x hx a ha => (hvar hx).2.1 m (IdemAlg.wnuOp m) a ha, hpoly.2⟩, hdom_sub,
    Set.Subset.antisymm (fun _ hσ => ⟨fun x => hdom_sub x.val (hσ.1 x), hσ.2⟩)
      fun σ hσ => ⟨fun x => (hvar x.isLt).2.2.2.1 (σ x) (hσ.1 x)
        ⟨_, (MultiSortedCSP.shrunkSubinstance_spec.{0} d K₁ hwf x.isLt (hσ.1 x)).2.2.2.2.2.2.1
          σ hσ rfl⟩, hσ.2⟩, fun hnosh => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hdom
    have heq := (hvar (List.mem_range.mp hx)).1
    rw [hget_lt (List.mem_range.mp hx)] at heq
    exact (mem_canonDom.mp (heq ▸ hv)).1
  · refine MultiSortedCSP.isIrreducible_of_subgen_shrunkProjSAT hw_idem hwf hpoly
      fun x hnt S hS_sub hS_gen => ?_
    have hdom_eq : K'.domSet d x.val = K₁.domSet d x.val :=
      Set.eq_of_subset_of_ncard_le (hdom_sub x.val) (Nat.le_of_not_lt <| by
        have h1 : (irredDoms.getD x.val []).length = (K'.domSet d x.val).ncard := by
          rw [(hvar x.isLt).1, length_canonDom]
          rfl
        exact h1 ▸ length_canonDom d (K₁.domains.getD x.val []) ▸ hnosh x.val x.isLt)
        (Set.toFinite _)
    have hsub := (hvar x.isLt).2.2.2.2 (Subtype.val '' S)
      (hS_sub.image (B := IdemAlg.wnuAlg m w hw_idem) Subtype.val
        fun {n} g _ => match n, g with | _, ⟨rfl⟩ => rfl)
      (fun a ha hsat => ⟨⟨a, ha⟩, hS_gen ⟨a, ha⟩ hsat, rfl⟩) hnt
    exact Set.eq_univ_of_forall fun a =>
      let ⟨_, ha', heq⟩ := (hdom_eq ▸ hsub) a.property
      Subtype.ext heq ▸ ha'

/-- Bridge identifying the `IdemAlg.wnuAlg` subalgebra induced on `domListSet d (K.domains.getD y)`
with `K.domWNUAlg`. -/
public theorem domWNUAlg_eq_subtypeAlg {d m : ℕ} [NeZero m] {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a} {K : MultiSortedCSP}
    (hpoly : K.HasPolymorphism d w) (y : Fin K.numVars)
    (hsub : (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d (K.domains.getD y.val []))) :
    hsub.subtypeAlg = K.domWNUAlg d w hw_idem hpoly y := by
  dsimp only [IdemAlg.IsSubalg.subtypeAlg, MultiSortedCSP.domWNUAlg, IdemAlg.wnuAlg]
  congr 1
  funext n f _
  rcases f with ⟨rfl⟩
  rfl

/-- Shared specification for shrinking a single variable domain `x` of `K₁` to a canonical proper
`w`-closed subset `S` via `setVarDom K₁ x S` while preserving the `evalMultiLinear d K₁ q` image. -/
theorem setVarDom_proj_step_spec {d m : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K₁ : MultiSortedCSP} {q : MultiLinearQuot} {x : ℕ} {S : List ℕ}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (hwf : K₁.WellFormed d) (hpoly : K₁.HasPolymorphism d w)
    (hq : IsValidLinearQuot d K₁ w q) (hx : x < K₁.numVars)
    (hScanon : S = canonDom d S) (hSsub : domListSet d S ⊂ K₁.domSet d x)
    (hSclosed : ∀ a : Fin m → Fin d, (∀ i, a i ∈ domListSet d S) → w a ∈ domListSet d S)
    (hlift :
      (∀ y : Fin K₁.numVars,
        (K₁.domWNUAlg d w hw_idem hpoly y).IsSpecialWNUTerm (IdemAlg.wnuTerm m)) →
      (∀ t : Fin m → ∀ y : Fin K₁.numVars, K₁.domSet d y.val,
        evalMultiLinear d K₁ q (fun y =>
          ((IdemAlg.pi fun y => K₁.domWNUAlg d w hw_idem hpoly y).op
            (IdemAlg.wnuOp m) t y).val) =
          ∑ i : Fin m, evalMultiLinear d K₁ q (fun y => (t i y).val)) →
      ∀ σ ∈ K₁.solutionSet d,
        ∃ τ ∈ K₁.solutionSet d, τ ⟨x, hx⟩ ∈ domListSet d S ∧
          evalMultiLinear d K₁ q τ = evalMultiLinear d K₁ q σ) :
    let K' := setVarDom K₁ x S
    K'.WellFormed d ∧ K'.HasPolymorphism d w ∧
    (∀ y, K'.domSet d y ⊆ K₁.domSet d y) ∧
    totalDomCard d K' < totalDomCard d K₁ ∧
    evalMultiLinear d K' q '' K'.solutionSet d =
      evalMultiLinear d K₁ q '' K₁.solutionSet d := by
  dsimp only
  have hdom (y : ℕ) : (setVarDom K₁ x S).domSet d y =
      if y = x then domListSet d S else K₁.domSet d y := by
    ext a
    simp only [MultiSortedCSP.domSet, domListSet, setVarDom, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_zipIdx, Set.mem_ofPred_eq]
    by_cases hy : y < K₁.domains.length
    · simp only [List.getElem?_eq_getElem hy, Option.map_some, Option.getD_some, zero_add,
        beq_iff_eq]
      split_ifs <;> rfl
    · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hy), Option.map_none, Option.getD_none,
        ite_eq_right (fun h : y = x => hy (h ▸ hwf.1.symm ▸ hx)), Set.mem_ofPred_eq]
  have hdom_sub (y : ℕ) : (setVarDom K₁ x S).domSet d y ⊆ K₁.domSet d y :=
    hdom y ▸ if hy : y = x then (ite_eq_left hy).symm ▸ hy ▸ hSsub.subset
      else (ite_eq_right hy).symm ▸ Set.Subset.rfl
  refine ⟨⟨by simp only [setVarDom, List.length_map, List.length_zipIdx, hwf.1],
      fun dom hd v hv => ?_, hwf.2.2⟩, ?_, hdom_sub, ?_, Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨⟨d₀, y⟩, hdy, rfl⟩ := List.mem_map.mp hd
    dsimp only at hv
    split_ifs at hv
    · exact List.mem_range.mp (List.mem_filter.mp (hScanon ▸ hv)).1
    · exact hwf.2.1 d₀ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hdy)) v hv
  · refine ⟨fun y hy a ha => ?_, hpoly.2⟩
    rw [hdom] at ha ⊢
    split_ifs at ha ⊢ with hyx
    · exact hSclosed a ha
    · exact hpoly.1 y hy a ha
  · refine Finset.sum_lt_sum (fun y _ => Set.ncard_le_ncard (hdom_sub y.val) (Set.toFinite _))
      ⟨⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    simpa only [hdom, ↓reduceIte] using Set.ncard_lt_ncard hSsub (Set.toFinite _)
  · exact fun _ ⟨σ, hσ, h⟩ => ⟨σ, ⟨fun y => hdom_sub y.val (hσ.1 y), hσ.2⟩, h⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    have hspec_dom (y : Fin K₁.numVars) :
        (K₁.domWNUAlg d w hw_idem hpoly y).IsSpecialWNUTerm (IdemAlg.wnuTerm m) :=
      domWNUAlg_eq_subtypeAlg hpoly y
        (fun n f a ha => match n, f with | _, ⟨rfl⟩ => hpoly.1 y.val y.isLt a ha) ▸
        hspec.subtype _
    have hψ (t : Fin m → ∀ y : Fin K₁.numVars, K₁.domSet d y.val) :
        evalMultiLinear d K₁ q (fun y =>
          ((IdemAlg.pi fun y => K₁.domWNUAlg d w hw_idem hpoly y).op
            (IdemAlg.wnuOp m) t y).val) =
          ∑ i : Fin m, evalMultiLinear d K₁ q (fun y => (t i y).val) := by
      funext k
      have hk : k.val < q.length := by simpa only [coordModuli, List.length_map] using k.isLt
      have hq_k := hq q[k.val] (List.getElem_mem hk)
      have haux {p} (hp : q[k.val].prime = p) :
          ((q[k.val].table.getD (w fun i => (t i ⟨q[k.val].var, hq_k.1⟩).val).val 0 : ℕ) : ZMod p) =
            ∑ i : Fin m, ((q[k.val].table.getD (t i ⟨q[k.val].var, hq_k.1⟩).val 0 : ℕ) : ZMod p) :=
        hp ▸ hq_k.2.2.2.2.2 _ fun i => (t i ⟨q[k.val].var, hq_k.1⟩).property
      have hmod : q[k.val].prime = (coordModuli q)[k] := (List.getElem_map LinearCoord.prime).symm
      simpa only [evalMultiLinear, hq_k.1, ↓reduceDIte, Finset.sum_apply, IdemAlg.pi,
        MultiSortedCSP.domWNUAlg, IdemAlg.wnuAlg_op] using haux hmod
    obtain ⟨τ, hτ, hτx, hψeq⟩ := hlift hspec_dom hψ σ hσ
    refine ⟨τ, ⟨fun y => ?_, hτ.2⟩, hψeq⟩
    rw [hdom]
    split_ifs with hyx
    · exact (Fin.ext hyx : y = ⟨x, hx⟩) ▸ hτx
    · exact hτ.1 y

/-- Types 1–2 (`binAbsOrCenterTable`) reduction preserves `evalMultiLinear d K₁ q` image via
`MultiSortedCSP.proj_preserved_of_binAbs_or_center`. -/
theorem binAbs_or_center_step_spec {d m : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K₁ : MultiSortedCSP} {q : MultiLinearQuot} {x : ℕ} {B : List ℕ}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (hwf : K₁.WellFormed d) (hcc : K₁.IsCycleConsistent d) (hirr : K₁.IsIrreducible d)
    (hpoly : K₁.HasPolymorphism d w) (hq : IsValidLinearQuot d K₁ w q)
    (hx : x < K₁.numVars) (hBcanon : B = canonDom d B)
    (hBne : (domListSet d B).Nonempty) (hBsub : domListSet d B ⊂ K₁.domSet d x)
    (hBtype :
      let B' : Set (K₁.domSet d x) := {a | a.val ∈ domListSet d B}
      (K₁.domWNUAlg d w hw_idem hpoly ⟨x, hx⟩).IsBinAbsorbing B' ∨
      (K₁.domWNUAlg d w hw_idem hpoly ⟨x, hx⟩).IsCentralSubalg B') :
    let K' := setVarDom K₁ x B
    K'.WellFormed d ∧ K'.HasPolymorphism d w ∧
    (∀ y, K'.domSet d y ⊆ K₁.domSet d y) ∧
    totalDomCard d K' < totalDomCard d K₁ ∧
    evalMultiLinear d K' q '' K'.solutionSet d =
      evalMultiLinear d K₁ q '' K₁.solutionSet d := by
  refine setVarDom_proj_step_spec hspec hwf hpoly hq hx hBcanon hBsub
    (fun a ha => (hBtype.elim (fun ⟨_, ht⟩ => ht.1) (fun ⟨⟨_, _, ht⟩, _⟩ => ht.1))
      m (IdemAlg.wnuOp m) (fun k => ⟨a k, hBsub.subset (ha k)⟩) ha)
    fun hspec_dom hψ σ hσ => ?_
  obtain ⟨a₀, ha₀⟩ := hBne
  obtain ⟨τ, hτ, ⟨_, ha, haeq⟩, hψeq⟩ := K₁.proj_preserved_of_binAbs_or_center hw_idem hwf hcc
    hirr hpoly hspec_dom ⟨x, hx⟩ ⟨⟨a₀, hBsub.subset ha₀⟩, ha₀⟩ hBtype
    (fun f => evalMultiLinear d K₁ q (fun y => (f y).val)) hψ hσ
  exact ⟨τ, hτ, haeq ▸ ha, hψeq⟩

/-- Type 3 (`pcClassTable`) reduction preserves `evalMultiLinear d K₁ q` image via
`MultiSortedCSP.proj_preserved_of_pc_quotient`. -/
theorem pc_quotient_step_spec {d m : ℕ} [NeZero m]
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {K₁ : MultiSortedCSP} {q : MultiLinearQuot} {x : ℕ} {C : List ℕ}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (hwf : K₁.WellFormed d) (hcc : K₁.IsCycleConsistent d) (hirr : K₁.IsIrreducible d)
    (hpoly : K₁.HasPolymorphism d w) (hq : IsValidLinearQuot d K₁ w q)
    (hx : x < K₁.numVars)
    (hBAF : (K₁.domWNUAlg d w hw_idem hpoly ⟨x, hx⟩).IsBinAbsFree)
    (hCF : (K₁.domWNUAlg d w hw_idem hpoly ⟨x, hx⟩).IsCentralFree)
    (hCcanon : C = canonDom d C)
    (hCsub : domListSet d C ⊂ K₁.domSet d x)
    (hCtype : ∃ (θ : SetRel (K₁.domSet d x) (K₁.domSet d x))
      (hθ : (K₁.domWNUAlg d w hw_idem hpoly ⟨x, hx⟩).IsCong θ)
      (a₀ : K₁.domSet d x),
      hθ.quotAlg.IsPolynomiallyComplete ∧
      ∀ b : K₁.domSet d x, b.val ∈ domListSet d C ↔ (a₀, b) ∈ θ) :
    let K' := setVarDom K₁ x C
    K'.WellFormed d ∧ K'.HasPolymorphism d w ∧
    (∀ y, K'.domSet d y ⊆ K₁.domSet d y) ∧
    totalDomCard d K' < totalDomCard d K₁ ∧
    evalMultiLinear d K' q '' K'.solutionSet d =
      evalMultiLinear d K₁ q '' K₁.solutionSet d := by
  obtain ⟨θ, hθ, a₀, hPC, hCiff⟩ := hCtype
  refine setVarDom_proj_step_spec hspec hwf hpoly hq hx hCcanon hCsub (fun a ha => by
      let A_x := K₁.domWNUAlg d w hw_idem hpoly ⟨x, hx⟩
      have hmem : (A_x.op (IdemAlg.wnuOp m) fun _ => a₀,
          A_x.op (IdemAlg.wnuOp m) fun k => ⟨a k, hCsub.1 (ha k)⟩) ∈ θ :=
        hθ.2.op_mem (IdemAlg.wnuOp m) _ fun k => (hCiff ⟨a k, hCsub.1 (ha k)⟩).mp (ha k)
      exact (hCiff _).mpr (A_x.op_idem (IdemAlg.wnuOp m) a₀ ▸ hmem))
    fun hspec_dom hψ σ hσ => ?_
  obtain ⟨τ, hτ, ha₀τ, hψeq⟩ := K₁.proj_preserved_of_pc_quotient hw_idem hwf hcc hirr hpoly
    hspec_dom ⟨x, hx⟩ hBAF hCF hθ hPC a₀
    (fun s => evalMultiLinear d K₁ q fun y => (s y).val) hψ hσ
  exact ⟨τ, hτ, (hCiff ⟨τ ⟨x, hx⟩, hτ.1 ⟨x, hx⟩⟩).mpr ha₀τ, hψeq⟩

/-- Step 3 Condition 3 (`K*` pin filter via `recH`): shrinking preserves `solutionSet d` and
`HasPolymorphism d w`, and when no domain shrinks `K_crit` satisfies Condition 3 all-covers
subdirectness. -/
theorem condition3_step_spec {d m r_max M H : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K₁ : MultiSortedCSP}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecH : SolverOracleSpec d r_max (M + 2) H w recH)
    (hwf : K₁.WellFormed d) (hloc : K₁.isLocallyNonempty = true)
    (hcc : K₁.IsCycleConsistent d) (hirr : K₁.IsIrreducible d)
    (hnd : ∀ c ∈ K₁.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : K₁.HasPolymorphism d w)
    (hM : MaxDomCard d (M + 2) K₁) (hH : Deficit.Bound d (H + 1) K₁) :
    let K_crit := critDecomposeCSP d r_max tables K₁
    let K_star := uniqueCoverCSP d r_max tables K_crit
    let c3Doms := (List.range K₁.numVars).map fun x =>
      let dom := canonDom d (K₁.domains.getD x [])
      dom.filter fun a =>
        (recH ((K_star.fixVar x a).cycleConsistentClosure d) []).isSome
    let K' : MultiSortedCSP := { K₁ with domains := c3Doms }
    K'.WellFormed d ∧ K'.HasPolymorphism d w ∧
    (∀ x, K'.domSet d x ⊆ K₁.domSet d x) ∧
    K'.solutionSet d = K₁.solutionSet d ∧
    ((∀ x < K₁.numVars, ¬ (c3Doms.getD x []).length < (canonDom d (K₁.domains.getD x [])).length) →
      ∃ (hwfC : K_crit.WellFormed d) (hpolyC : K_crit.HasPolymorphism d w),
        K_crit.numVars = K₁.numVars ∧
        K_crit.domains = K₁.domains ∧
        K_crit.IsWeakeningOf d K₁ ∧
        K_crit.solutionSet d = K₁.solutionSet d ∧
        K_crit.IsCycleConsistent d ∧
        K_crit.IsIrreducible d ∧
        (∀ c ∈ K_crit.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
        ∀ (x : Fin K_crit.numVars) (a : K_crit.domSet d x.val),
          ∃ σ ∈ K_crit.allCoversSolutionSet d w hw_idem hwfC hpolyC, σ x = a.val) := by
  intro K_crit K_star c3Doms K'
  obtain ⟨hwfC, hpolyC, hweakC, h1cC, hsolC, hcritC⟩ :=
    critDecomposeCSP_spec htab hwf hpoly hnd hcc.1
  obtain ⟨hwfS, hpolyS, hndS, hcovS, hsolS⟩ := uniqueCoverCSP_spec htab hwfC hpolyC hcritC
  have hrec_iff {x : ℕ} (hx : x < K₁.numVars) {a : Fin d} (ha : a ∈ K₁.domSet d x) :
      (recH ((K_star.fixVar x a.val).cycleConsistentClosure d) []).isSome = true ↔
        ∃ σ ∈ K_star.solutionSet d, σ ⟨x, hx⟩ = a := by
    obtain ⟨hwfF, hsubF, _, hsolF, hpolyF⟩ := MultiSortedCSP.fixVar_spec hwfS hx ha
    obtain ⟨hwfP, _, hsolP⟩ := MultiSortedCSP.cycleConsistentClosure_spec d _ hwfF
    obtain ⟨hsubP, hcsP, _⟩ := cycleConsistentClosure_monotone_spec d (K_star.fixVar x a.val)
    have hndP : ∀ c ∈ ((K_star.fixVar x a.val).cycleConsistentClosure d).constraints,
        c.scope.Nodup ∧ c.scope.length ≤ r_max := fun c hc => by
      obtain ⟨b, hb, hsc, _⟩ := hcsP c hc
      exact hsc ▸ hndS b hb
    have hne := hrecH.isSome_nil_iff hwfP hndP
      (MultiSortedCSP.cycleConsistentClosure_preserves_polymorphism d _ hwfF
        (hpolyF hw_idem hpolyS))
      (maxDomCard_mono_dom hM rfl fun y => (hsubP y).trans (hsubF y))
      (Deficit.step3 hH hwf hloc hweakC (fun c hc => (hcritC c hc).1) hcovS rfl hwfS ha)
    exact hne.trans ⟨fun ⟨σ, hσ⟩ => ⟨σ, (hsolF σ).mp (hsolP ▸ hσ)⟩,
      fun ⟨σ, hσ⟩ => ⟨σ, hsolP.symm ▸ (hsolF σ).mpr hσ⟩⟩
  have hdomK' (x : ℕ) (a : Fin d) : a ∈ K'.domSet d x ↔ a ∈ K₁.domSet d x ∧
      (recH ((K_star.fixVar x a.val).cycleConsistentClosure d) []).isSome = true := by
    by_cases hx : x < K₁.numVars
    · simp only [K', c3Doms, MultiSortedCSP.domSet, Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hx, Option.map_some, Option.getD_some,
        List.mem_filter, mem_canonDom, a.isLt, true_and]
    · have hrg : (List.range K₁.numVars)[x]? = none :=
        List.getElem?_eq_none (by simpa only [List.length_range] using Nat.le_of_not_lt hx)
      simp only [K', c3Doms, MultiSortedCSP.domSet, Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
        List.getElem?_map, hrg, List.getElem?_eq_none (hwf.1.symm ▸ Nat.le_of_not_lt hx),
        Option.map_none, Option.getD_none, List.not_mem_nil, false_and]
  have hdom_sub : ∀ x, K'.domSet d x ⊆ K₁.domSet d x := fun x a ha => ((hdomK' x a).mp ha).1
  refine ⟨⟨by simp only [K', c3Doms, List.length_map, List.length_range], fun _ hdom v hv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hdom
      exact (mem_canonDom.mp (List.mem_filter.mp hv).1).1, hwf.2.2⟩,
    ⟨fun x hx a ha => by
      have ha' := fun j => (hdomK' x (a j)).mp (ha j)
      choose σ hσ hσx using fun j => (hrec_iff hx (ha' j).1).mp (ha' j).2
      refine (hdomK' x (w a)).mpr ⟨hpoly.1 x hx a fun j => (ha' j).1,
        (hrec_iff hx (hpoly.1 x hx a fun j => (ha' j).1)).mpr
          ⟨_, (isSubalg_solutionSet_wnu hw_idem hpolyS).op_mem (IdemAlg.wnuOp m) σ hσ, by
            change w (fun j => σ j ⟨x, hx⟩) = w a
            simp_rw [hσx]⟩⟩, hpoly.2⟩,
    hdom_sub, Set.Subset.antisymm (fun _ hσ => ⟨fun x => hdom_sub x.val (hσ.1 x), hσ.2⟩)
      fun σ hσ => ?_, fun hfix => ?_⟩
  · have hσC : σ ∈ K_crit.solutionSet d := hsolC.symm ▸ hσ
    have hσS : σ ∈ K_star.solutionSet d := hsolS.symm ▸ ⟨hσC.1, fun k R' hR' =>
      hR'.2.1 (hσC.2 _ (List.getElem_mem k.isLt)).2⟩
    exact ⟨fun x => (hdomK' x.val (σ x)).mpr ⟨hσ.1 x, (hrec_iff x.isLt (hσ.1 x)).mpr ⟨σ, hσS, rfl⟩⟩,
      hσ.2⟩
  · have hirrC : K_crit.IsIrreducible d := fun J hwfJ ⟨h1, h2, h3⟩ h1cJ hlocJ hconn hunl =>
      hirr J hwfJ ⟨h1, h2, fun b hb => by
        obtain ⟨f, hf, i₁, hs₁, hr₁⟩ := h3 b hb
        obtain ⟨c, hc, i₂, hs₂, hr₂⟩ := hweakC.2.2 f hf
        exact ⟨c, hc, i₂ ∘ i₁, fun k => (hs₂ (i₁ k)).trans (hs₁ k), fun t ht => hr₁ _ (hr₂ t ht)⟩⟩
        h1cJ hlocJ hconn hunl
    refine ⟨hwfC, hpolyC, rfl, rfl, hweakC, hsolC,
      (MultiSortedCSP.isWeakeningOf_spec hweakC).2.2.2.1 h1cC hcc, hirrC,
      fun c hc => ⟨(hcritC c hc).1, (hcritC c hc).2.1⟩, fun x a => ?_⟩
    have hget : c3Doms.getD x.val [] = (canonDom d (K₁.domains.getD x.val [])).filter
        fun v => (recH ((K_star.fixVar x.val v).cycleConsistentClosure d) []).isSome := by
      simp only [c3Doms, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show x.val < K₁.numVars from x.isLt), Option.map_some,
        Option.getD_some]
    have hlen := Nat.le_antisymm (List.length_filter_le _ _)
      (Nat.le_of_not_lt (hget ▸ hfix x.val x.isLt))
    exact hsolS ▸ (hrec_iff x.isLt a.property).mp
      (List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist hlen) _
        (mem_canonDom.mpr ⟨a.val.isLt, a.property⟩))

/-- `List.findSome?` over `List.range K.numVars` returning `some (x, B)` extracts the in-range
variable index `x`, nontrivial canonical domain length, and successful lookup `f`. -/
theorem findSome?_canonDom_eq_some {d : ℕ} {K : MultiSortedCSP}
    {f : List ℕ → Option (List ℕ)} {x : ℕ} {B : List ℕ}
    (h : (List.range K.numVars).findSome? (fun y =>
      let dom := canonDom d (K.domains.getD y [])
      if 2 ≤ dom.length then (f dom).map (y, ·) else none) = some (x, B)) :
    x < K.numVars ∧ 2 ≤ (canonDom d (K.domains.getD x [])).length ∧
      f (canonDom d (K.domains.getD x [])) = some B := by
  obtain ⟨_, y, _, hsplit, hfy, _⟩ := List.findSome?_eq_some_iff.mp h
  have hy : y < K.numVars := List.mem_range.mp (hsplit ▸ by simp)
  dsimp only at hfy
  by_cases hge : 2 ≤ (canonDom d (K.domains.getD y [])).length
  · rw [ite_eq_left hge] at hfy
    obtain ⟨B₀, hlu, hpeq⟩ := Option.map_eq_some_iff.mp hfy
    exact ⟨(Prod.mk.inj hpeq).1 ▸ hy, (Prod.mk.inj hpeq).1 ▸ hge,
      (Prod.mk.inj hpeq).1 ▸ (Prod.mk.inj hpeq).2 ▸ hlu⟩
  · rw [ite_eq_right hge] at hfy
    cases hfy

/-- `List.findSome?` over `List.range K.numVars` returning `none` implies `f` returns `none` on
every nontrivial canonical variable domain of `K`. -/
theorem findSome?_canonDom_eq_none {d : ℕ} {K : MultiSortedCSP}
    {f : List ℕ → Option (List ℕ)}
    (h : (List.range K.numVars).findSome? (fun y =>
      let dom := canonDom d (K.domains.getD y [])
      if 2 ≤ dom.length then (f dom).map (y, ·) else none) = none)
    (y : Fin K.numVars) (hnt : (K.domSet d y.val).Nontrivial) :
    f (canonDom d (K.domains.getD y.val [])) = none := by
  have hge : 2 ≤ (canonDom d (K.domains.getD y.val [])).length :=
    length_canonDom d _ ▸ Set.one_lt_ncard_iff_nontrivial.mpr hnt
  simpa only [hge, ↓reduceIte, Option.map_eq_none_iff] using
    List.findSome?_eq_none_iff.mp h y.val (List.mem_range.mpr y.isLt)

/-- Replacing `K.domains` with pointwise-smaller domains strictly reduces `totalDomCard d` when
`List.any` detects a strictly shorter domain list and every modified entry is already canonical. -/
theorem totalDomCard_lt_of_any {d : ℕ} {K : MultiSortedCSP} {doms : List (List ℕ)}
    (hsub : ∀ x, ({ K with domains := doms } : MultiSortedCSP).domSet d x ⊆ K.domSet d x)
    (hcan : ∀ x < K.numVars, doms.getD x [] ≠ canonDom d (K.domains.getD x []) →
      doms.getD x [] = canonDom d (doms.getD x []))
    (hshr : ((List.range K.numVars).any fun x =>
      decide ((doms.getD x []).length < (canonDom d (K.domains.getD x [])).length)) = true) :
    totalDomCard d { K with domains := doms } < totalDomCard d K := by
  obtain ⟨x, hxR, hltD⟩ := List.any_eq_true.mp hshr
  have hx := List.mem_range.mp hxR
  have hlt := of_decide_eq_true hltD
  have hc := hcan x hx fun heq => Nat.lt_irrefl _ (heq ▸ hlt)
  refine Finset.sum_lt_sum (fun y _ => Set.ncard_le_ncard (hsub y.val))
    ⟨⟨x, hx⟩, Finset.mem_univ _, ?_⟩
  have hl1 := length_canonDom d (doms.getD x [])
  have hl2 := length_canonDom d (K.domains.getD x [])
  dsimp only [MultiSortedCSP.domSet, domListSet] at hl1 hl2 ⊢
  rw [← hc] at hl1
  omega

/-- Step 3 (`c3Shrank`) branch invariant of `outerStep` on a Type-4 cycle-consistent irreducible
instance `K₁`. -/
theorem outerStep_cond3_spec {d m r_max M H : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K₁ : MultiSortedCSP} {q : MultiLinearQuot}
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecH : SolverOracleSpec d r_max (M + 2) H w recH)
    (hwf₁ : K₁.WellFormed d) (hloc : K₁.isLocallyNonempty = true)
    (hcc₁ : K₁.IsCycleConsistent d) (hirr₁ : K₁.IsIrreducible d)
    (hnd₁ : ∀ c ∈ K₁.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly₁ : K₁.HasPolymorphism d w)
    (hM₁ : MaxDomCard d (M + 2) K₁) (hH₁ : Deficit.Bound d (H + 1) K₁)
    (htype4 : ∀ y : Fin K₁.numVars, (K₁.domSet d y.val).Nontrivial →
      (K₁.domWNUAlg d w hw_idem hpoly₁ y).IsBinAbsFree ∧
      (K₁.domWNUAlg d w hw_idem hpoly₁ y).IsCentralFree ∧
      ∀ (θ : SetRel (K₁.domSet d y.val) (K₁.domSet d y.val))
        (hθ : (K₁.domWNUAlg d w hw_idem hpoly₁ y).IsCong θ),
        θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete) :
    let K_star := uniqueCoverCSP d r_max tables (critDecomposeCSP d r_max tables K₁)
    let c3Doms := (List.range K₁.numVars).map fun x =>
      (canonDom d (K₁.domains.getD x [])).filter fun a =>
        (recH ((K_star.fixVar x a).cycleConsistentClosure d) []).isSome
    let c3Shrank := (List.range K₁.numVars).any fun x =>
      decide ((c3Doms.getD x []).length < (canonDom d (K₁.domains.getD x [])).length)
    let K' := if c3Shrank then { K₁ with domains := c3Doms } else K₁
    K'.numVars = K₁.numVars ∧ (∀ x, K'.domSet d x ⊆ K₁.domSet d x) ∧ K'.WellFormed d ∧
    (∀ c ∈ K'.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧ K'.HasPolymorphism d w ∧
    MaxDomCard d (M + 2) K' ∧ Deficit.Bound d (H + 1) K' ∧
    evalMultiLinear d K' q '' K'.solutionSet d =
      evalMultiLinear d K₁ q '' K₁.solutionSet d ∧
    (totalDomCard d K' < totalDomCard d K₁ ∨
      (K' = K₁ ∧ c3Shrank = false ∧
        OuterFixedPoint r_max (M + 2) (H + 1) tables w hw_idem K₁ K₁ q)) := by
  intro K_star c3Doms c3Shrank
  obtain ⟨hwfC3, hpolyC3, hsubC3, hsolC3, hcond3Imp⟩ :=
    condition3_step_spec htab hrecH hwf₁ hloc hcc₁ hirr₁ hnd₁ hpoly₁ hM₁ hH₁
  dsimp only
  by_cases hc3S : c3Shrank = true
  · rw [ite_eq_left hc3S]
    refine ⟨rfl, hsubC3, hwfC3, hnd₁, hpolyC3, maxDomCard_mono_dom hM₁ rfl hsubC3,
      Deficit.restrict hH₁ hsubC3 rfl, congrArg (evalMultiLinear d K₁ q '' ·) hsolC3,
      Or.inl (totalDomCard_lt_of_any hsubC3 (fun x hx _ => ?_) hc3S)⟩
    simp only [c3Doms, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hx, Option.map_some, Option.getD_some]
    exact (canonDom_filter_canonDom d _ _).symm
  · have hc3SF : c3Shrank = false := Bool.eq_false_iff.mpr hc3S
    rw [ite_eq_right hc3S]
    have hcond3 := hcond3Imp fun x hx hlt =>
      List.any_eq_false.mp hc3SF x (List.mem_range.mpr hx) (decide_eq_true hlt)
    exact ⟨rfl, fun _ => Set.Subset.rfl, hwf₁, hnd₁, hpoly₁, hM₁, hH₁, rfl, Or.inr ⟨rfl, hc3SF,
      ⟨rfl, fun _ => Set.Subset.rfl, hwf₁, hnd₁, hpoly₁, hloc, hcc₁, hirr₁, hM₁, hH₁, htype4,
        hcond3, rfl⟩⟩⟩

/-- Steps 2–3 (`baOpt`, `pcOpt`, and `c3Shrank`) branch invariant of `outerStep` on an already
cycle-consistent, non-full, irreducible instance `K₁`. -/
theorem outerStep_step23_spec {d m r_max M H : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K₁ : MultiSortedCSP} {q : MultiLinearQuot}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecH : SolverOracleSpec d r_max (M + 2) H w recH)
    (hwf₁ : K₁.WellFormed d) (hloc : K₁.isLocallyNonempty = true)
    (hcc₁ : K₁.IsCycleConsistent d) (hirr₁ : K₁.IsIrreducible d)
    (hnd₁ : ∀ c ∈ K₁.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly₁ : K₁.HasPolymorphism d w)
    (hM₁ : MaxDomCard d (M + 2) K₁) (hH₁ : Deficit.Bound d (H + 1) K₁)
    (hq₁ : IsValidLinearQuot d K₁ w q)
    (hfullF : isAllFull d r_max K₁ = false)
    (hirrSF : (let irredDoms := (List.range K₁.numVars).map (fun y =>
        let dom := canonDom d (K₁.domains.getD y [])
        if 2 ≤ dom.length then
          lookupSubgenW tables (dom.filter fun a => (recM (K₁.shrunkSubinstance d y a) []).isSome)
        else dom)
      (List.range K₁.numVars).any fun x =>
        decide ((irredDoms.getD x []).length < (canonDom d (K₁.domains.getD x [])).length)) =
      false) :
    match outerStep d r_max tables recM recH (some K₁) with
    | none => False
    | some K' =>
      K'.numVars = K₁.numVars ∧ (∀ x, K'.domSet d x ⊆ K₁.domSet d x) ∧ K'.WellFormed d ∧
      (∀ c ∈ K'.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧ K'.HasPolymorphism d w ∧
      MaxDomCard d (M + 2) K' ∧ Deficit.Bound d (H + 1) K' ∧
      evalMultiLinear d K' q '' K'.solutionSet d =
        evalMultiLinear d K₁ q '' K₁.solutionSet d ∧
      (totalDomCard d K' < totalDomCard d K₁ ∨
        (outerStep d r_max tables recM recH (some K') = some K' ∧
          OuterFixedPoint r_max (M + 2) (H + 1) tables w hw_idem K₁ K' q)) := by
  have hfix := MultiSortedCSP.cycleConsistentClosure_eq_self_of_isCycleConsistent hwf₁ hcc₁
  have hsub_dom (y : Fin K₁.numVars) :
      (IdemAlg.wnuAlg m w hw_idem).IsSubalg (domListSet d (K₁.domains.getD y.val [])) :=
    fun n f a ha => match n, f with | _, ⟨rfl⟩ => hpoly₁.1 y.val y.isLt a ha
  dsimp only [outerStep]
  rw [hfix]
  simp only [hloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfullF, hirrSF]
  set baOpt := (List.range K₁.numVars).findSome? fun x =>
    let dom := canonDom d (K₁.domains.getD x [])
    if 2 ≤ dom.length then (tables.binAbsOrCenterTable.lookup dom).map (x, ·) else none
  have hpick {tbl : List (List ℕ × List ℕ)} {p : ℕ × List ℕ}
      (hp : ((List.range K₁.numVars).findSome? fun x =>
        let dom := canonDom d (K₁.domains.getD x [])
        if 2 ≤ dom.length then (tbl.lookup dom).map (x, ·) else none) = some p) :=
    let ⟨hx, hge, hlu⟩ := findSome?_canonDom_eq_some (f := fun k => tbl.lookup k) hp
    (⟨hx, Set.one_lt_ncard_iff_nontrivial.mp (length_canonDom d _ ▸ hge), hlu⟩ :
      p.1 < K₁.numVars ∧ (K₁.domSet d p.1).Nontrivial ∧
        tbl.lookup (canonDom d (K₁.domains.getD p.1 [])) = some p.2)
  have hstep {K' : MultiSortedCSP} {P : Prop}
      (hn : K'.numVars = K₁.numVars) (hc : K'.constraints = K₁.constraints)
      (h : K'.WellFormed d ∧ K'.HasPolymorphism d w ∧ (∀ x, K'.domSet d x ⊆ K₁.domSet d x) ∧
        totalDomCard d K' < totalDomCard d K₁ ∧
        evalMultiLinear d K' q '' K'.solutionSet d = evalMultiLinear d K₁ q '' K₁.solutionSet d) :=
    And.intro hn <| And.intro h.2.2.1 <| And.intro h.1 <| And.intro (hc ▸ hnd₁) <|
      And.intro h.2.1 <| And.intro (maxDomCard_mono_dom hM₁ hn h.2.2.1) <|
        And.intro (Deficit.restrict hH₁ h.2.2.1 hc) <|
          And.intro h.2.2.2.2 (Or.inl h.2.2.2.1 : _ ∨ P)
  cases hba : baOpt with
  | some p =>
    obtain ⟨hx, hnt, hlu⟩ := hpick hba
    obtain ⟨hBc, hBne, hBss, hBt⟩ :=
      hlu ▸ htab.binAbsOrCenter_spec (K₁.domains.getD p.1 []) (hsub_dom ⟨p.1, hx⟩) hnt
    rw [domWNUAlg_eq_subtypeAlg hpoly₁ ⟨p.1, hx⟩ (hsub_dom ⟨p.1, hx⟩)] at hBt
    exact hstep rfl rfl
      (binAbs_or_center_step_spec hspec hwf₁ hcc₁ hirr₁ hpoly₁ hq₁ hx hBc hBne hBss hBt)
  | none =>
    have hBAFCF (y : Fin K₁.numVars) (hnt : (K₁.domSet d y.val).Nontrivial) :=
      domWNUAlg_eq_subtypeAlg hpoly₁ y (hsub_dom y) ▸
        findSome?_canonDom_eq_none (f := fun k => tables.binAbsOrCenterTable.lookup k) hba y hnt ▸
        htab.binAbsOrCenter_spec (K₁.domains.getD y.val []) (hsub_dom y) hnt
    set pcOpt := (List.range K₁.numVars).findSome? fun x =>
      let dom := canonDom d (K₁.domains.getD x [])
      if 2 ≤ dom.length then (tables.pcClassTable.lookup dom).map (x, ·) else none
    cases hpc : pcOpt with
    | some p =>
      obtain ⟨hx, hnt, hlu⟩ := hpick hpc
      have h12 := hBAFCF ⟨p.1, hx⟩ hnt
      have h12' := domWNUAlg_eq_subtypeAlg hpoly₁ ⟨p.1, hx⟩ (hsub_dom ⟨p.1, hx⟩) ▸ h12
      obtain ⟨hCc, _, hCss, hCt⟩ :=
        hlu ▸ htab.pcClass_spec (K₁.domains.getD p.1 []) (hsub_dom ⟨p.1, hx⟩) hnt h12'.1 h12'.2
      rw [domWNUAlg_eq_subtypeAlg hpoly₁ ⟨p.1, hx⟩ (hsub_dom ⟨p.1, hx⟩)] at hCt
      exact hstep rfl rfl
        (pc_quotient_step_spec hspec hwf₁ hcc₁ hirr₁ hpoly₁ hq₁ hx h12.1 h12.2 hCc hCss hCt)
    | none =>
      have htype4 (y : Fin K₁.numVars) (hnt : (K₁.domSet d y.val).Nontrivial) :=
        have h12 := hBAFCF y hnt
        have h12' := domWNUAlg_eq_subtypeAlg hpoly₁ y (hsub_dom y) ▸ h12
        have h3 := findSome?_canonDom_eq_none (f := fun k => tables.pcClassTable.lookup k) hpc y hnt
          ▸ htab.pcClass_spec (K₁.domains.getD y.val []) (hsub_dom y) hnt h12'.1 h12'.2
        And.intro h12.1 (And.intro h12.2 (domWNUAlg_eq_subtypeAlg hpoly₁ y (hsub_dom y) ▸ h3))
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        outerStep_cond3_spec htab hrecH hwf₁ hloc hcc₁ hirr₁ hnd₁ hpoly₁ hM₁ hH₁ htype4 (q := q)
      split_ifs at h1 h2 h3 h4 h5 h6 h7 h9 ⊢ with hc3S
      · rw [ite_eq_left hc3S] at h8
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl (h9.resolve_right fun h => by
          rw [hc3S] at h
          cases h.2.1)⟩
      · rw [ite_eq_right hc3S] at h8
        refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
          Or.inr ⟨?_, (h9.resolve_left (Nat.lt_irrefl _)).2.2⟩⟩
        rw [show K₁.cycleConsistentClosure d = K₁ from hfix]
        dsimp only [baOpt] at hba
        dsimp only [pcOpt] at hpc
        simp only [hloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfullF, hirrSF, hba, hpc,
          hc3S]

/-- Single-round invariant of `outerStep`: either returns `none` (when `K.solutionSet d = ∅`),
strictly decreases `totalDomCard d`, or reaches a fixed point (`isAllFull` or `OuterFixedPoint`). -/
theorem outerStep_spec {d m r_max M H : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K : MultiSortedCSP} {q : MultiLinearQuot}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hrecH : SolverOracleSpec d r_max (M + 2) H w recH)
    (hwf : K.WellFormed d) (hnd : ∀ c ∈ K.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : K.HasPolymorphism d w)
    (hM : MaxDomCard d (M + 2) K) (hH : Deficit.Bound d (H + 1) K)
    (hq : IsValidLinearQuot d K w q) :
    match outerStep d r_max tables recM recH (some K) with
    | none => K.solutionSet d = ∅
    | some K' =>
      K'.numVars = K.numVars ∧
      (∀ x, K'.domSet d x ⊆ K.domSet d x) ∧
      K'.WellFormed d ∧
      (∀ c ∈ K'.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
      K'.HasPolymorphism d w ∧
      MaxDomCard d (M + 2) K' ∧
      Deficit.Bound d (H + 1) K' ∧
      evalMultiLinear d K' q '' K'.solutionSet d =
        evalMultiLinear d K q '' K.solutionSet d ∧
      (totalDomCard d K' < totalDomCard d K ∨
        (outerStep d r_max tables recM recH (some K') = some K' ∧
          K'.isLocallyNonempty = true ∧
          (isAllFull d r_max K' = true ∨
            OuterFixedPoint r_max (M + 2) (H + 1) tables w hw_idem K K' q))) := by
  let K₁ := K.cycleConsistentClosure d
  obtain ⟨hwf₁, hcc₁, hsol₁⟩ := MultiSortedCSP.cycleConsistentClosure_spec d K hwf
  obtain ⟨hdom₁, hcs₁, _⟩ := cycleConsistentClosure_monotone_spec d K
  have hnd₁ : ∀ c ∈ K₁.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max := fun c hc =>
    let ⟨c₀, hc₀, hsc, _⟩ := hcs₁ c hc
    hsc ▸ hnd c₀ hc₀
  have hpoly₁ := MultiSortedCSP.cycleConsistentClosure_preserves_polymorphism d K hwf hpoly
  have hM₁ : MaxDomCard d (M + 2) K₁ := maxDomCard_mono_dom hM rfl hdom₁
  have hH₁ := Deficit.closure hH hwf.2.2 fun c hc => (hnd c hc).1
  have hq₁ : IsValidLinearQuot d K₁ w q := fun c hc =>
    let ⟨h1, h2, h3, h4, h5, h6⟩ := hq c hc
    ⟨h1, h2, h3, h4, h5, fun a ha => h6 a fun k => hdom₁ _ (ha k)⟩
  have hcard₁ : totalDomCard d K₁ ≤ totalDomCard d K :=
    Finset.sum_le_sum fun y _ => Set.ncard_le_ncard (hdom₁ y.val)
  have hproj₁ : evalMultiLinear d K₁ q '' K₁.solutionSet d =
      evalMultiLinear d K q '' K.solutionSet d := congrArg (evalMultiLinear d K q '' ·) hsol₁
  have hK₁_fix : K₁.cycleConsistentClosure d = K₁ :=
    MultiSortedCSP.cycleConsistentClosure_eq_self_of_isCycleConsistent hwf₁ hcc₁
  have hstep_eq : outerStep d r_max tables recM recH (some K) =
      outerStep d r_max tables recM recH (some K₁) := by
    dsimp only [outerStep]
    rw [show K.cycleConsistentClosure d = K₁ from rfl, hK₁_fix]
  rw [hstep_eq]
  by_cases hloc : K₁.isLocallyNonempty = true
  · by_cases hfull : isAllFull d r_max K₁ = true
    · have hres : outerStep d r_max tables recM recH (some K₁) = some K₁ := by
        dsimp only [outerStep]
        rw [hK₁_fix]
        simp only [hloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfull]
      rw [hres]
      exact ⟨rfl, hdom₁, hwf₁, hnd₁, hpoly₁, hM₁, hH₁, hproj₁, Or.inr ⟨hres, hloc, Or.inl hfull⟩⟩
    · have hfullF : isAllFull d r_max K₁ = false := Bool.eq_false_iff.mpr hfull
      set irredShrank := (let irredDoms := (List.range K₁.numVars).map (fun y =>
          let dom := canonDom d (K₁.domains.getD y [])
          if 2 ≤ dom.length then
            lookupSubgenW tables (dom.filter fun a => (recM (K₁.shrunkSubinstance d y a) []).isSome)
          else dom)
        (List.range K₁.numVars).any fun x =>
          decide ((irredDoms.getD x []).length < (canonDom d (K₁.domains.getD x [])).length))
      obtain ⟨hwfI, hpolyI, hsubI, hsolI, hirrImp⟩ :=
        makeIrreducible_step_spec htab hrecM hwf₁ hnd₁ hpoly₁ hM₁
      by_cases hirrS : irredShrank = true
      · dsimp only [outerStep]
        rw [hK₁_fix]
        simp only [hloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfullF]
        rw [ite_eq_left hirrS]
        refine ⟨rfl, fun y => (hsubI y).trans (hdom₁ y), hwfI, hnd₁, hpolyI,
          maxDomCard_mono_dom hM₁ rfl hsubI, Deficit.restrict hH₁ hsubI rfl,
          (congrArg (evalMultiLinear d K₁ q '' ·) hsolI).trans hproj₁,
          Or.inl (lt_of_lt_of_le (totalDomCard_lt_of_any hsubI (fun x hx hne => ?_) hirrS) hcard₁)⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx,
          Option.map_some, Option.getD_some] at hne ⊢
        split_ifs at hne ⊢
        · exact (canonDom_filter_canonDom d _ _ ▸ htab.subgenW_spec _).1
        · exact absurd rfl hne
      · have hirrSF : irredShrank = false := Bool.eq_false_iff.mpr hirrS
        have hirr₁ := hirrImp fun x hx hlt =>
          List.any_eq_false.mp hirrSF x (List.mem_range.mpr hx) (decide_eq_true hlt)
        have h23 := outerStep_step23_spec hspec htab hrecH hwf₁ hloc hcc₁ hirr₁ hnd₁ hpoly₁
          hM₁ hH₁ hq₁ hfullF hirrSF
        cases ho : outerStep d r_max tables recM recH (some K₁) with
        | none =>
          dsimp only [K₁] at ho
          simp only [ho] at h23
        | some K' =>
          dsimp only [K₁] at ho
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := by simpa only [ho] using h23
          exact ⟨h1, fun y => (h2 y).trans (hdom₁ y), h3, h4, h5, h6, h7, h8.trans hproj₁,
            h9.elim (fun hlt => Or.inl (lt_of_lt_of_le hlt hcard₁)) fun ⟨hfp_eq, fp⟩ =>
              Or.inr ⟨hfp_eq, fp.loc, Or.inr ⟨fp.numVars_eq,
                fun y => (fp.dom_sub y).trans (hdom₁ y),
                fp.wf, fp.nodup_ar, fp.poly, fp.loc, fp.cc, fp.irred, fp.maxDom, fp.deficit,
                fp.type4, fp.cond3, fp.proj_eq.trans hproj₁⟩⟩⟩
  · have hlocF : K₁.isLocallyNonempty = false := Bool.eq_false_iff.mpr hloc
    dsimp only [outerStep]
    rw [hK₁_fix]
    simp only [hlocF, Bool.not_false, ↓reduceIte]
    exact hsol₁ ▸ Set.eq_empty_iff_forall_notMem.mpr fun σ hσ =>
      hloc ((MultiSortedCSP.isLocallyNonempty_iff hwf₁).mpr
        ⟨fun x => ⟨σ x, hσ.1 x⟩, fun c hc => ⟨_, (hσ.2 c hc).2⟩⟩)

public section

/-! ### Public cross-module base-case and outer-loop theorems -/

/-- Exactness of the base-case branch (`!K.isLocallyNonempty`, `M ≤ 1`, `H = 0`, or
`isAllFull d r_max K = true`): returns the exact product of per-variable domain images via
`solveMultiLinear ⟨K.numVars, K.domains, []⟩ q` when `K.isLocallyNonempty && isAllFull d r_max K`,
and `none` otherwise. -/
theorem baseCase_computeLinearImage_spec {d m r_max M H : ℕ}
    {w : (Fin m → Fin d) → Fin d} {K : MultiSortedCSP} {q : MultiLinearQuot}
    (hm : 2 ≤ m) (hwf : K.WellFormed d)
    (har : ∀ c ∈ K.constraints, c.scope.length ≤ r_max)
    (hpoly : K.HasPolymorphism d w)
    (hM : MaxDomCard d M K) (hH : Deficit.Bound d H K)
    (hq : IsValidLinearQuot d K w q)
    (hbase : K.isLocallyNonempty = false ∨ M ≤ 1 ∨ H = 0 ∨ isAllFull d r_max K = true) :
    let res := if K.isLocallyNonempty && isAllFull d r_max K then
      solveMultiLinear ⟨K.numVars, K.domains, []⟩ q
    else none
    MultiPrimeCoset.optToSet (coordModuli q) res =
      evalMultiLinear d K q '' K.solutionSet d ∧
    ∀ C, res = some C → C.WellFormed (coordModuli q) ∧ cosetEntriesLt d C := by
  dsimp only
  by_cases hrun : (K.isLocallyNonempty && isAllFull d r_max K) = true
  · rw [ite_eq_left hrun]
    have hfull : isAllFull d r_max K = true := ((Bool.and_eq_true _ _).mp hrun).2
    have hzero : Deficit.Bound d 0 K := (isAllFull_eq_true_iff hwf har).mp hfull
    have hsol : K.solutionSet d = {σ | ∀ x : Fin K.numVars, σ x ∈ K.domSet d x.val} :=
      Set.Subset.antisymm (fun _ hσ => hσ.1) (Deficit.zero hzero hwf)
    rw [hsol]
    exact solveMultiLinear_empty_constraints_spec hm hwf hpoly hq
  · rw [ite_eq_right hrun]
    have hempty : K.solutionSet d = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun σ hσ => ?_
      cases hloc : K.isLocallyNonempty with
      | false =>
        have htrue : K.isLocallyNonempty = true :=
          (MultiSortedCSP.isLocallyNonempty_iff hwf).mpr
            ⟨fun x => ⟨σ x, hσ.1 x⟩, fun c hc =>
              let ⟨_, hmem⟩ := hσ.2 c hc
              ⟨_, hmem⟩⟩
        exact Bool.false_ne_true (hloc.symm.trans htrue)
      | true =>
        have hnotfull : isAllFull d r_max K ≠ true := fun hfull =>
          hrun (by simp only [hloc, hfull, Bool.and_self])
        have hnotzero : ¬ Deficit.Bound d 0 K := fun hz =>
          hnotfull ((isAllFull_eq_true_iff hwf har).mpr hz)
        rcases hbase with hfl | hM1 | hH0 | hfull
        · exact Bool.false_ne_true (hfl.symm.trans hloc)
        · unfold Deficit.Bound at hnotzero
          push Not at hnotzero
          obtain ⟨c, hc, hpos⟩ := hnotzero
          obtain ⟨t, ht⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
          obtain ⟨hscope, hmem⟩ := hσ.2 c hc
          have heq : (fun i : Fin c.scope.length => (t i).val) =
              fun i : Fin c.scope.length => σ ⟨c.scope[i.val], hscope i⟩ := by
            funext i
            have hsub : (K.domSet d c.scope[i.val]).Subsingleton :=
              Set.not_nontrivial_iff.mp fun hnt =>
                Nat.not_lt_of_le ((hM ⟨c.scope[i.val], hscope i⟩).trans hM1)
                  (Set.one_lt_ncard_iff_nontrivial.mpr hnt)
            exact hsub (t i).property (hσ.1 ⟨c.scope[i.val], hscope i⟩)
          exact ht (show (fun i => (t i).val) ∈ c.relSet d from heq ▸ hmem)
        · exact hnotzero (hH0 ▸ hH)
        · exact hnotfull hfull
    refine ⟨?_, fun _ hC => nomatch hC⟩
    rw [hempty, Set.image_empty]
    rfl

/-- Exactness of `outerLoop`: after `K.numVars * d + 1` iterations, either `outerLoop` returns
`none` (certifying `K.solutionSet d = ∅`) or `some K_fin` preserving the `q`-image with either
`isAllFull d r_max K_fin = true` or `OuterFixedPoint`. -/
theorem outerLoop_spec {d m r_max M H : ℕ} [NeZero m]
    {tables : TemplateTables} {w : (Fin m → Fin d) → Fin d}
    {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    {K : MultiSortedCSP} {q : MultiLinearQuot}
    (hspec : (IdemAlg.wnuAlg m w hw_idem).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (htab : ValidTemplateTables r_max w hw_idem tables)
    (hrecM : SolverOracleSpec d r_max (M + 1) (max 1 (d ^ r_max)) w recM)
    (hrecH : SolverOracleSpec d r_max (M + 2) H w recH)
    (hwf : K.WellFormed d) (hnd : ∀ c ∈ K.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max)
    (hpoly : K.HasPolymorphism d w)
    (hM : MaxDomCard d (M + 2) K) (hH : Deficit.Bound d (H + 1) K)
    (hq : IsValidLinearQuot d K w q) :
    match outerLoop d r_max tables recM recH K with
    | none => K.solutionSet d = ∅
    | some K_fin =>
      K_fin.numVars = K.numVars ∧
      (∀ x, K_fin.domSet d x ⊆ K.domSet d x) ∧
      K_fin.WellFormed d ∧
      (∀ c ∈ K_fin.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
      K_fin.HasPolymorphism d w ∧
      K_fin.isLocallyNonempty = true ∧
      MaxDomCard d (M + 2) K_fin ∧
      Deficit.Bound d (H + 1) K_fin ∧
      evalMultiLinear d K_fin q '' K_fin.solutionSet d =
        evalMultiLinear d K q '' K.solutionSet d ∧
      (isAllFull d r_max K_fin = true ∨
        OuterFixedPoint r_max (M + 2) (H + 1) tables w hw_idem K K_fin q) := by
  have hnone : ∀ n : ℕ, (outerStep d r_max tables recM recH)^[n] none = none := fun n =>
    Function.iterate_fixed rfl n
  have hiter : ∀ (n : ℕ) (K_cur : MultiSortedCSP),
      K_cur.numVars = K.numVars →
      (∀ x, K_cur.domSet d x ⊆ K.domSet d x) →
      K_cur.WellFormed d →
      (∀ c ∈ K_cur.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) →
      K_cur.HasPolymorphism d w →
      MaxDomCard d (M + 2) K_cur →
      Deficit.Bound d (H + 1) K_cur →
      evalMultiLinear d K_cur q '' K_cur.solutionSet d =
        evalMultiLinear d K q '' K.solutionSet d →
      totalDomCard d K_cur < n →
      match (outerStep d r_max tables recM recH)^[n] (some K_cur) with
      | none => K.solutionSet d = ∅
      | some K_fin =>
        K_fin.numVars = K.numVars ∧
        (∀ x, K_fin.domSet d x ⊆ K.domSet d x) ∧
        K_fin.WellFormed d ∧
        (∀ c ∈ K_fin.constraints, c.scope.Nodup ∧ c.scope.length ≤ r_max) ∧
        K_fin.HasPolymorphism d w ∧
        K_fin.isLocallyNonempty = true ∧
        MaxDomCard d (M + 2) K_fin ∧
        Deficit.Bound d (H + 1) K_fin ∧
        evalMultiLinear d K_fin q '' K_fin.solutionSet d =
          evalMultiLinear d K q '' K.solutionSet d ∧
        (isAllFull d r_max K_fin = true ∨
          OuterFixedPoint r_max (M + 2) (H + 1) tables w hw_idem K K_fin q) := by
    intro n
    induction n with
    | zero =>
      intro K_cur _ _ _ _ _ _ _ _ hlt
      exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro K_cur hnum hdom hwf_c hnd_c hpoly_c hM_c hH_c hproj_c hlt
      have hq_c : IsValidLinearQuot d K_cur w q := fun c hc =>
        let ⟨h1, h2, h3, h4, h5, h6⟩ := hq c hc
        ⟨hnum.symm ▸ h1, h2, h3, h4, h5, fun a ha => h6 a fun k => hdom _ (ha k)⟩
      have hstep := outerStep_spec hspec htab hrecM hrecH hwf_c hnd_c hpoly_c hM_c hH_c hq_c
      rw [Function.iterate_succ_apply]
      cases ho : outerStep d r_max tables recM recH (some K_cur) with
      | none =>
        rw [ho] at hstep
        rw [hnone n]
        exact Set.image_eq_empty.mp (hproj_c.symm.trans (by rw [hstep, Set.image_empty]))
      | some K' =>
        rw [ho] at hstep
        obtain ⟨hnum', hdom', hwf', hnd', hpoly', hM', hH', hproj', hprog⟩ := hstep
        have hnumK := hnum'.trans hnum
        have hdomK : ∀ x, K'.domSet d x ⊆ K.domSet d x := fun x => (hdom' x).trans (hdom x)
        have hprojK := hproj'.trans hproj_c
        rcases hprog with hdec | ⟨hfix, hloc', hdone⟩
        · exact ih K' hnumK hdomK hwf' hnd' hpoly' hM' hH' hprojK
            (Nat.lt_of_lt_of_le hdec (Nat.le_of_lt_succ hlt))
        · rw [Function.iterate_fixed hfix n]
          refine ⟨hnumK, hdomK, hwf', hnd', hpoly', hloc', hM', hH', hprojK, ?_⟩
          exact hdone.imp_right fun fp =>
            ⟨hnumK, hdomK, fp.wf, fp.nodup_ar, fp.poly, fp.loc, fp.cc, fp.irred,
              fp.maxDom, fp.deficit, fp.type4, fp.cond3, hprojK⟩
  have hbound : totalDomCard d K < K.numVars * d + 1 := by
    refine Nat.lt_succ_of_le ?_
    calc totalDomCard d K
        = ∑ x : Fin K.numVars, (K.domSet d x.val).ncard := rfl
      _ ≤ ∑ _x : Fin K.numVars, d := by
          refine Finset.sum_le_sum fun x _ => ?_
          simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
            Set.ncard_le_ncard (Set.subset_univ (K.domSet d x.val)) (Set.toFinite _)
      _ = K.numVars * d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hiter (K.numVars * d + 1) K rfl (fun _ => Set.Subset.rfl) hwf hnd hpoly hM hH rfl hbound

end

end Cslib.Complexity.FinCSP.ZhukSolver
