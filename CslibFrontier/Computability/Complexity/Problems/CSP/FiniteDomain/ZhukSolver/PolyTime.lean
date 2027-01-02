/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Defs

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Deficit
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.LinearOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform Multi-Tape Polynomial-Time Certificates for the Zhuk Solver

Internal complexity-certification module proving `ComputableInPolyTime` for `stepBody` given
polynomial-time certificates for the two lower-rank oracles `recM` and `recH`, and lifting it by
nested structural induction on the template constants `(M, H)` to
`computableInPolyTime_computeLinearImage`:
1. Constant-depth `allTuplesBounded`, `canonDom`, `defectCard`, and finite constant-table lookups.
2. `outerLoop`: certified via `ComputableInPolyTime.iterate_spec` using a uniform per-domain
   encoded-length bound `max D_tab (encMultiSortedCSP K₀).length` (with fixed `numVars` and
   non-increasing `encList encMultiConstraint K.constraints` length) across `outerStep`.
3. `greedyWeaken`: certified via `ComputableInPolyTime.foldlWith_inv` using the deduplicated
   bounded-arity replacement pool `greedyWeakenReplPool`, bounding `|J.constraints|` by
   `|K.constraints| + C * |V|^{maxPosLen}` (where `C` is the number of critical factors in
   `tables.critDecompTable` and `V = greedyWeakenVars K`).
4. `linearLoop`: certified via `ComputableInPolyTime.iterateWith_spec` using fixed `B.moduli`
   and uniform `< P := linearLoopPrimeBound tables` entry bounds on `MultiPrimeCoset`.
5. `computableInPolyTime_stepBody` → `computableInPolyTime_computeLinearImage`.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_computeLinearImage`

## References

* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Turing.MultiTapeTM

/-! ### Internal polynomial-time decomposition lemmas -/

/-- Polynomial-time certificate for `canonDom d`. -/
theorem computableInPolyTime_canonDom (d : ℕ) :
    ComputableInPolyTime (canonDom d) (encList encUnary) (encList encUnary) := by
  polytime [canonDom]

/-- Polynomial-time certificate for fixed-depth `allTuplesBounded r`. -/
theorem computableInPolyTime_allTuplesBounded (r : ℕ) :
    ComputableInPolyTime (allTuplesBounded r)
      (encList (encList encUnary)) (encList (encList encUnary)) := by
  induction r with
  | zero =>
    have heq : allTuplesBounded 0 = fun l => if l.isEmpty then [[]] else [] := by
      funext l
      cases l <;> rfl
    rw [heq]
    polytime
  | succ r ih =>
    have heq : allTuplesBounded (r + 1) = fun l =>
        if l.isEmpty then [[]]
        else (l.headD []).flatMap fun a => (allTuplesBounded r l.tail).map (a :: ·) := by
      funext l
      cases l <;> rfl
    rw [heq]
    have _ := ih
    polytime

/-- Polynomial-time certificate for `defectCard d r_max` and `isAllFull d r_max`. -/
theorem computableInPolyTime_defectCard (d r_max : ℕ) :
    ComputableInPolyTime (fun p : MultiSortedCSP × MultiConstraint => defectCard d r_max p.1 p.2)
      (encProd encMultiSortedCSP encMultiConstraint) encUnary ∧
    ComputableInPolyTime (isAllFull d r_max) encMultiSortedCSP encBool := by
  have hd : ComputableInPolyTime
      (fun p : MultiSortedCSP × MultiConstraint => defectCard d r_max p.1 p.2)
      (encProd encMultiSortedCSP encMultiConstraint) encUnary := by
    have _ := computableInPolyTime_canonDom d
    have _ := computableInPolyTime_allTuplesBounded r_max
    polytime [defectCard]
  refine ⟨hd, ?_⟩
  polytime [isAllFull]

/-- Shared polynomial-time certificates for canonical constraint keying, per-constraint table
lookups, and constraint-list deduplication. -/
theorem computableInPolyTime_constraintTableOps (d r_max : ℕ) (tables : TemplateTables) :
    ComputableInPolyTime
      (fun p : List (List ℕ) × MultiConstraint => canonConstraintKey d r_max p.1 p.2)
      (encProd (encList (encList encUnary)) encMultiConstraint)
      (encProd (encList (encList encUnary)) (encList (encList encUnary))) ∧
    ComputableInPolyTime
      (fun p : List (List ℕ) × MultiConstraint =>
        critDecomposeConstraint d r_max tables p.1 p.2)
      (encProd (encList (encList encUnary)) encMultiConstraint) (encList encMultiConstraint) ∧
    ComputableInPolyTime
      (fun p : List (List ℕ) × MultiConstraint => uniqueCoverConstraint d r_max tables p.1 p.2)
      (encProd (encList (encList encUnary)) encMultiConstraint) encMultiConstraint ∧
    ComputableInPolyTime (fun l : List MultiConstraint => l.eraseDups)
      (encList encMultiConstraint) (encList encMultiConstraint) := by
  have _ := computableInPolyTime_canonDom d
  have _ := computableInPolyTime_allTuplesBounded r_max
  let encKey := encProd (encList (encList encUnary)) (encList (encList encUnary))
  have hkey : ComputableInPolyTime
      (fun p : List (List ℕ) × MultiConstraint => canonConstraintKey d r_max p.1 p.2)
      (encProd (encList (encList encUnary)) encMultiConstraint) encKey := by
    polytime [canonConstraintKey]
  have _ := ComputableInPolyTime.listLookup_with (encK := encKey)
    (encV := encList (encProd (encList encUnary) (encList (encList encUnary))))
    (ComputableInPolyTime.const tables.critDecompTable) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.listLookup_with (encK := encKey)
    (encV := encList (encList encUnary))
    (ComputableInPolyTime.const tables.uniqueCoverTable) ComputableInPolyTime.id'
  refine ⟨hkey, ?_, by polytime [uniqueCoverConstraint],
    ComputableInPolyTime.eraseDupsByWithInput (encA := encMultiConstraint)
      (list := id) (r := fun _ a b => a == b) (by polytime) (by polytime)⟩
  unfold critDecomposeConstraint
  option_match_to_elim
  polytime

/-- Polynomial-time certificates for constant-table lookups (`critDecomposeConstraint`,
`critDecomposeCSP`, `uniqueCoverConstraint`, `uniqueCoverCSP`, `buildMinLinearQuot`,
`restrictToFibre`). -/
theorem computableInPolyTime_tableHelpers (d r_max : ℕ) (tables : TemplateTables) :
    ComputableInPolyTime (critDecomposeCSP d r_max tables)
      encMultiSortedCSP encMultiSortedCSP ∧
    ComputableInPolyTime (uniqueCoverCSP d r_max tables)
      encMultiSortedCSP encMultiSortedCSP ∧
    ComputableInPolyTime (buildMinLinearQuot d tables)
      encMultiSortedCSP encMultiLinearQuot ∧
    ComputableInPolyTime
      (fun p : (MultiSortedCSP × MultiLinearQuot) × List ℕ => restrictToFibre p.1.1 p.1.2 p.2)
      (encProd encSolverInput (encList encNat)) encMultiSortedCSP := by
  have _ := computableInPolyTime_canonDom d
  obtain ⟨_, _, _, _⟩ := computableInPolyTime_constraintTableOps d r_max tables
  refine ⟨by polytime [critDecomposeCSP], by polytime [uniqueCoverCSP], ?_,
    by polytime [restrictToFibre]⟩
  have _ := ComputableInPolyTime.listLookup_with (encK := encList encUnary)
    (encV := encList (encProd encNat (encList encNat)))
    (ComputableInPolyTime.const tables.linearTable) ComputableInPolyTime.id'
  unfold buildMinLinearQuot
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for one round of `outerStep` given oracle certificates `hM` and
`hH`. -/
theorem computableInPolyTime_outerStep (d r_max : ℕ) (tables : TemplateTables)
    {recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset)
    (hH : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recH p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime (outerStep d r_max tables recM recH)
      encOptMultiSortedCSP encOptMultiSortedCSP := by
  have _ := hM
  have _ := hH
  have _ := computableInPolyTime_canonDom d
  have _ := computableInPolyTime_tableHelpers d r_max tables
  have _ := (computableInPolyTime_defectCard d r_max).2
  have _ : ComputableInPolyTime
      (fun p : (MultiSortedCSP × ℕ) × ℕ => p.1.1.fixVar p.1.2 p.2)
      (encProd (encProd encMultiSortedCSP encUnary) encUnary) encMultiSortedCSP := by
    polytime [MultiSortedCSP.fixVar]
  have hlookup (tbl : List (List ℕ × List ℕ)) :=
    ComputableInPolyTime.listLookup_with (encK := encList encUnary) (encV := encList encUnary)
      (ComputableInPolyTime.const tbl) ComputableInPolyTime.id'
  have _ := hlookup tables.subgenWTable
  have _ := hlookup tables.binAbsOrCenterTable
  have _ := hlookup tables.pcClassTable
  have hsome : ComputableInPolyTime
      (fun K : MultiSortedCSP => outerStep d r_max tables recM recH (some K))
      encMultiSortedCSP encOptMultiSortedCSP := by
    unfold outerStep
    option_match_to_elim
    polytime [lookupSubgenW, setVarDom]
  refine (ComputableInPolyTime.optionElimWithInput
    (encC := encOptMultiSortedCSP)
    (body := fun _ K => outerStep d r_max tables recM recH (some K))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const none)
    (hsome.comp (ComputableInPolyTime.snd _ _))).of_enc_eq ?_
  rintro (_ | K)
  · rfl
  · rfl

/-- Per-domain bounded encoded-length invariant (`max D_tab (encMultiSortedCSP K₀).length`) and
polynomial-time certificate for `outerLoop` via `ComputableInPolyTime.iterate_spec`. -/
theorem computableInPolyTime_outerLoop (d r_max : ℕ) (tables : TemplateTables)
    {recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset)
    (hH : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recH p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime (outerLoop d r_max tables recM recH)
      encMultiSortedCSP encOptMultiSortedCSP := by
  let allTbl := tables.subgenWTable ++ tables.binAbsOrCenterTable ++ tables.pcClassTable
  let D_tab := max (encList encUnary (List.range d)).length
    (allTbl.toFinset.sup fun p => (encList encUnary p.2).length)
  have hsub_le {S} {l : List ℕ} (hl : l.Sublist (List.range d)) :
      (encList encUnary l).length ≤ max D_tab S :=
    (length_encList_sublist encUnary hl).trans ((le_max_left _ _).trans (le_max_left _ _))
  have htbl_le {S} {tbl : List (List ℕ × List ℕ)} {k v} (hv : tbl.lookup k = some v)
      (hsub : ∀ p ∈ tbl, p ∈ allTbl) : (encList encUnary v).length ≤ max D_tab S :=
    (Finset.le_sup (f := fun p : List ℕ × List ℕ => (encList encUnary p.2).length)
      (List.mem_toFinset.mpr (hsub (k, v) (List.mem_of_lookup_eq_some hv)))).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  let inv (K₀ : MultiSortedCSP) (_ : ℕ) : Option MultiSortedCSP → Prop
    | none => True
    | some K => K.numVars = K₀.numVars ∧ K.domains.length ≤ (encMultiSortedCSP K₀).length ∧
      (∀ dom ∈ K.domains, (encList encUnary dom).length ≤ max D_tab (encMultiSortedCSP K₀).length) ∧
      (encList encMultiConstraint K.constraints).length ≤ (encMultiSortedCSP K₀).length
  have hcc_inv {K₀ K} (hK : inv K₀ 0 (some K)) : inv K₀ 0 (some (K.cycleConsistentClosure d)) := by
    have hiter : ∀ n, inv K₀ 0 (some ((closureRound d)^[n] K)) := fun n => by
      induction n with
      | zero => exact hK
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨ih.1,
          by simpa only [closureRound, List.length_map, List.length_zipIdx] using ih.2.1,
          fun _ h => (List.mem_map.mp h).elim fun ⟨dom, _⟩ hm => hm.2 ▸
            (length_encList_sublist encUnary List.filter_sublist).trans
              (ih.2.2.1 dom (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hm.1))),
          (length_encList_map_le _ _ fun c _ => ?_).trans ih.2.2.2⟩
        have hsub : (encList (encList encUnary)
            (filterConstraint d ((closureRound d)^[n] K).domains c).tuples).length ≤ _ :=
          length_encList_sublist (encList encUnary) List.filter_sublist
        have hsc : (filterConstraint d ((closureRound d)^[n] K).domains c).scope = c.scope := rfl
        enc_len [encMultiConstraint_apply, hsc]
    exact ⟨hK.1, (hiter (K.numVars * d + 1)).2⟩
  have hfind_inv {K₀ K₁} (hK₁ : inv K₀ 0 (some K₁)) {tbl : List (List ℕ × List ℕ)} {p}
      (hp : (List.range K₁.numVars).findSome? (fun x =>
        if 2 ≤ (canonDom d (K₁.domains.getD x [])).length then
          (tbl.lookup (canonDom d (K₁.domains.getD x []))).map (x, ·) else none) = some p)
      (hsub : ∀ q ∈ tbl, q ∈ allTbl) : inv K₀ 0 (some (setVarDom K₁ p.1 p.2)) := by
    obtain ⟨x, _, hx⟩ := List.exists_of_findSome?_eq_some hp
    split_ifs at hx
    obtain ⟨B, hB, heq⟩ := Option.map_eq_some_iff.mp hx
    refine ⟨hK₁.1, by simpa only [setVarDom, List.length_map, List.length_zipIdx] using hK₁.2.1,
      fun _ hdom' => (List.mem_map.mp hdom').elim fun ⟨old, _⟩ h => ?_, hK₁.2.2.2⟩
    rw [← h.2]
    dsimp only
    split_ifs
    · exact (Prod.mk.inj heq).2 ▸ htbl_le hB hsub
    · exact hK₁.2.2.1 old (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h.1))
  have hnv_le (K₀ : MultiSortedCSP) : K₀.numVars ≤ (encMultiSortedCSP K₀).length := by
    enc_len [encMultiSortedCSP_apply]
  let size (K₀) := let S₀ := (encMultiSortedCSP K₀).length
    2 * S₀ + 2 * (S₀ * (2 * (D_tab + S₀) + 1)) + S₀ + 4
  unfold outerLoop
  refine (ComputableInPolyTime.iterate_spec (count := fun K : MultiSortedCSP => K.numVars * d + 1)
    (init := some) (step := outerStep d r_max tables recM recH) (by polytime) (by polytime)
    (computableInPolyTime_outerStep d r_max tables hM hH)
    inv ?_ ?_ (size := size) (by growth_poly [size]) ?_).1
  · exact fun K₀ => ⟨rfl, (length_le_length_encList (encList encUnary) K₀.domains).trans
      (by enc_len [encMultiSortedCSP_apply]), fun dom hd =>
      (SizedListEncoding.length_elem_le (encL := encList (encList encUnary)) K₀.domains dom
        hd).trans ((by enc_len [encMultiSortedCSP_apply] :
          (encList (encList encUnary) K₀.domains).length ≤ _).trans (le_max_right _ _)),
      by enc_len [encMultiSortedCSP_apply]⟩
  · rintro K₀ _ (_ | K) _ hs
    · trivial
    have hK₁ := hcc_inv hs
    have hmap_inv (f : ℕ → List ℕ)
        (hf : ∀ x, (encList encUnary (f x)).length ≤ max D_tab (encMultiSortedCSP K₀).length) :
        inv K₀ 0 (some { K.cycleConsistentClosure d with
          domains := (List.range (K.cycleConsistentClosure d).numVars).map f }) :=
      ⟨hK₁.1, by simpa only [List.length_map, List.length_range] using hK₁.1 ▸ hnv_le K₀,
        fun _ hd => (List.mem_map.mp hd).elim fun x hx => hx.2 ▸ hf x, hK₁.2.2.2⟩
    unfold outerStep
    dsimp only
    split <;> try trivial
    split <;> try exact hK₁
    split
    · refine hmap_inv _ fun _ => ?_
      split_ifs <;> try exact hsub_le List.filter_sublist
      unfold lookupSubgenW
      cases hv : tables.subgenWTable.lookup _ with
      | none => exact hsub_le (List.filter_sublist.trans List.filter_sublist)
      | some v => exact htbl_le hv fun _ => List.mem_append_left _ ∘ List.mem_append_left _
    split <;> try exact hfind_inv hK₁ ‹_› fun _ =>
      List.mem_append_left _ ∘ List.mem_append_right _
    split <;> try exact hfind_inv hK₁ ‹_› fun _ => List.mem_append_right _
    split <;> try exact hK₁
    exact hmap_inv _ fun _ => hsub_le (List.filter_sublist.trans List.filter_sublist)
  · rintro K₀ _ (_ | K) _ ⟨h1, h2, h3, _⟩
    · simp only [encOptMultiSortedCSP, encSilentOption_none, List.length_nil, Nat.zero_le]
    have hnv : K.numVars ≤ (encMultiSortedCSP K₀).length := h1 ▸ hnv_le K₀
    have hdom := length_encList_le_mul (encList encUnary) h2 fun dom hd =>
      (h3 dom hd).trans (Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)
    have hpre : (encOptMultiSortedCSP (some K)).length ≤ 2 * K.numVars + 2 * (encList (encList
        encUnary) K.domains).length + (encList encMultiConstraint K.constraints).length + 3 := by
      enc_len [encOptMultiSortedCSP, encMultiSortedCSP_apply]
    dsimp only [size]
    omega

/-- Polynomial-time certificates for `framePointPasses` and `allFramePass`. -/
theorem computableInPolyTime_allFramePass (d r_max : ℕ) (tables : TemplateTables)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiSortedCSP) × List ℕ =>
        framePointPasses recM p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiLinearQuot encMultiSortedCSP) (encList encNat)) encBool ∧
    ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiPrimeCoset) × MultiSortedCSP =>
        allFramePass recM p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP) encBool := by
  have _ := (computableInPolyTime_tableHelpers d r_max tables).2.2.2
  have _ := computableInPolyTime_evalFramePoint
  have _ := MultiPrimeCoset.computableInPolyTime_witness
  have _ := hM
  have hf : ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiSortedCSP) × List ℕ =>
        framePointPasses recM p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiLinearQuot encMultiSortedCSP) (encList encNat)) encBool := by
    polytime [framePointPasses]
  exact ⟨hf, by polytime [allFramePass]⟩

/-- Polynomial-time certificate for a single `greedyWeakenStep`. -/
theorem computableInPolyTime_greedyWeakenStep (d r_max : ℕ) (tables : TemplateTables)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime
      (fun p : ((MultiLinearQuot × MultiPrimeCoset) × MultiSortedCSP) × MultiConstraint =>
        greedyWeakenStep d r_max tables recM p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP)
        encMultiConstraint) encMultiSortedCSP := by
  have _ := (computableInPolyTime_allFramePass d r_max tables hM).2
  obtain ⟨_, _, _, _⟩ := computableInPolyTime_constraintTableOps d r_max tables
  polytime [greedyWeakenStep]

/-- All critical-factor replacement constraints producible from `tables` over variables in `V`. -/
def greedyWeakenReplPool (tables : TemplateTables) (V : Finset ℕ) : Finset MultiConstraint :=
  (tables.critDecompTable.flatMap Prod.snd).toFinset.biUnion fun pf =>
    ((Fintype.piFinset fun _ : Fin pf.1.length => V).image List.ofFn).image fun sc => ⟨sc, pf.2⟩

/-- Variables referenced in `K.constraints` (plus default variable `0`). -/
def greedyWeakenVars (K : MultiSortedCSP) : Finset ℕ :=
  (0 :: K.constraints.flatMap (·.scope)).toFinset

/-- Loop invariant preserved by `greedyWeakenStep` and `greedyWeakenPass`: fixed header, either
unchanged or deduplicated constraints, and every constraint drawn from `K` or its finite
replacement pool. -/
def GreedyWeakenInv (tables : TemplateTables) (K J : MultiSortedCSP) : Prop :=
  J.numVars = K.numVars ∧ J.domains = K.domains ∧
    (J.constraints = K.constraints ∨ J.constraints.Nodup) ∧
    ∀ c ∈ J.constraints, c ∈ K.constraints ∨ c ∈ greedyWeakenReplPool tables (greedyWeakenVars K)

/-- `greedyWeakenStep` and `greedyWeakenPass` preserve `GreedyWeakenInv tables K`. -/
theorem greedyWeakenStep_and_pass_inv (d r_max : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (q_min : MultiLinearQuot) (B : MultiPrimeCoset) (K : MultiSortedCSP) :
    (∀ J c, GreedyWeakenInv tables K J → (∀ x ∈ c.scope, x ∈ greedyWeakenVars K) →
      GreedyWeakenInv tables K (greedyWeakenStep d r_max tables recM q_min B J c)) ∧
    (∀ J h, GreedyWeakenInv tables K J →
      GreedyWeakenInv tables K (greedyWeakenPass d r_max tables recM q_min B J h)) := by
  have hstep (J : MultiSortedCSP) (c : MultiConstraint) (hJ : GreedyWeakenInv tables K J)
      (hc : ∀ x ∈ c.scope, x ∈ greedyWeakenVars K) :
      GreedyWeakenInv tables K (greedyWeakenStep d r_max tables recM q_min B J c) := by
    unfold greedyWeakenStep
    dsimp only
    split_ifs
    · exact hJ
    · refine ⟨hJ.1, hJ.2.1, Or.inr List.nodup_eraseDups, fun c' hc' => ?_⟩
      rcases List.mem_append.mp (List.mem_eraseDups.mp hc') with hleft | hrepl
      · exact hJ.2.2.2 c' (List.mem_of_mem_filter hleft)
      · right
        unfold critDecomposeConstraint uniqueCoverConstraint at hrepl
        dsimp only at hrepl
        cases hfind : tables.critDecompTable.lookup
            (canonConstraintKey d r_max J.domains
              ⟨c.scope, (tables.uniqueCoverTable.lookup
                (canonConstraintKey d r_max J.domains c)).getD c.tuples⟩) with
        | none => simp [hfind] at hrepl
        | some factors =>
          simp only [hfind, List.mem_map] at hrepl
          obtain ⟨pf, hpf, rfl⟩ := hrepl
          refine Finset.mem_biUnion.mpr ⟨pf,
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨(_, factors),
              List.mem_of_lookup_eq_some hfind, hpf⟩),
            Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr
              ⟨fun j : Fin pf.1.length => c.scope.getD pf.1[j.val] 0,
                Fintype.mem_piFinset.mpr fun j => ?_,
                List.ext_getElem (by simp only [List.length_ofFn, List.length_map])
                  fun _ _ _ => by simp only [List.getElem_ofFn, List.getElem_map]⟩, rfl⟩⟩
          by_cases hi : pf.1[j.val] < c.scope.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact hc _ (List.getElem_mem hi)
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
              Option.getD_none]
            exact List.mem_toFinset.mpr (List.mem_cons_self ..)
  refine ⟨hstep, fun J h hJ => ?_⟩
  have hgo : ∀ (cs : List MultiConstraint) (acc : MultiSortedCSP), GreedyWeakenInv tables K acc →
      (∀ c ∈ cs, ∀ x ∈ c.scope, x ∈ greedyWeakenVars K) →
      GreedyWeakenInv tables K (cs.foldl (greedyWeakenStep d r_max tables recM q_min B) acc) := by
    intro cs
    induction cs with
    | nil => exact fun _ hacc _ => hacc
    | cons c cs ih =>
      exact fun _ hacc hcs => ih _ (hstep _ c hacc (hcs c (List.mem_cons_self ..)))
        fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
  refine hgo _ J hJ fun c hc x hx => ?_
  rcases hJ.2.2.2 c (List.mem_of_mem_filter hc) with hcK | hcP
  · exact List.mem_toFinset.mpr (List.mem_cons_of_mem 0 (List.mem_flatMap.mpr ⟨c, hcK, hx⟩))
  · obtain ⟨pf, _, hscI⟩ := Finset.mem_biUnion.mp hcP
    obtain ⟨_, hsc, hceq⟩ := Finset.mem_image.mp hscI
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hsc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa only [← hceq] using hx)
    exact Fintype.mem_piFinset.mp hf i

/-- Polynomial upper bound on `(encMultiSortedCSP J).length` under `GreedyWeakenInv tables K J`. -/
def greedyWeakenSizeBound (tables : TemplateTables) (S : ℕ) : ℕ :=
  let allFactors := (tables.critDecompTable.flatMap Prod.snd).toFinset
  let maxPosLen := allFactors.sup fun pf => pf.1.length
  let maxTupEnc := allFactors.sup fun pf => (encList (encList encUnary) pf.2).length
  S + (S + allFactors.card * (S + 2) ^ maxPosLen) *
    (2 * (S + 2 * (maxPosLen * (2 * S + 1)) + maxTupEnc + 1) + 1)

/-- Cardinality and entry-size bounds on `greedyWeakenVars K` and `greedyWeakenReplPool`. -/
theorem greedyWeakenReplPool_bounds (tables : TemplateTables) (K : MultiSortedCSP) :
    let S := (encMultiSortedCSP K).length
    let allFactors := (tables.critDecompTable.flatMap Prod.snd).toFinset
    let maxPosLen := allFactors.sup fun pf => pf.1.length
    (∀ x ∈ greedyWeakenVars K, x ≤ S) ∧
    (greedyWeakenReplPool tables (greedyWeakenVars K)).card ≤
      allFactors.card * (S + 2) ^ maxPosLen := by
  intro S allFactors maxPosLen
  have hKcs : (encList encMultiConstraint K.constraints).length ≤ S := by
    change _ ≤ (encMultiSortedCSP K).length
    enc_len [encMultiSortedCSP_apply]
  have hsum_sc : ∀ l : List MultiConstraint,
      (l.flatMap (·.scope)).length ≤ (encList encMultiConstraint l).length := by
    intro l
    induction l with
    | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_le]
    | cons c cs ih =>
      have := length_le_length_encList encUnary c.scope
      have : c.scope.length ≤ (encMultiConstraint c).length := by enc_len [encMultiConstraint_apply]
      simp only [List.flatMap_cons, List.length_append, encList_cons, length_delimit]
      omega
  have hVcard : (greedyWeakenVars K).card ≤ S + 1 :=
    (List.toFinset_card_le _).trans (by
      simpa only [List.length_cons] using
        Nat.add_le_add_right ((hsum_sc K.constraints).trans hKcs) 1)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [greedyWeakenVars, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
      List.mem_flatMap] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact Nat.zero_le S
    · have h1 : x ≤ (encList encUnary c.scope).length := by
        simpa only [encUnary_apply, List.length_replicate] using
          SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            c.scope x hxc
      have h2 : (encList encUnary c.scope).length ≤ (encMultiConstraint c).length := by
        enc_len [encMultiConstraint_apply]
      exact h1.trans (h2.trans ((SizedListEncoding.length_elem_le
        (encL := encList encMultiConstraint) K.constraints c hc).trans hKcs))
  · calc (greedyWeakenReplPool tables (greedyWeakenVars K)).card
        ≤ ∑ pf ∈ allFactors,
            ((Fintype.piFinset fun _ : Fin pf.1.length => greedyWeakenVars K).image
              List.ofFn).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _pf ∈ allFactors, (S + 2) ^ maxPosLen := Finset.sum_le_sum fun pf hpf =>
          Finset.card_image_le.trans <| by
            rw [Fintype.card_piFinset_const]
            exact (Nat.pow_le_pow_left (by omega) _).trans
              (Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := fun pf => pf.1.length) hpf))
      _ = allFactors.card * (S + 2) ^ maxPosLen := by simp only [Finset.sum_const, smul_eq_mul]

/-- Every state `J` satisfying `GreedyWeakenInv tables K J` has encoded length bounded by
`greedyWeakenSizeBound tables (encMultiSortedCSP K).length`. -/
theorem length_encMultiSortedCSP_of_greedyWeakenInv (tables : TemplateTables)
    (K J : MultiSortedCSP) (hJ : GreedyWeakenInv tables K J) :
    (encMultiSortedCSP J).length ≤ greedyWeakenSizeBound tables (encMultiSortedCSP K).length := by
  let S := (encMultiSortedCSP K).length
  let allFactors := (tables.critDecompTable.flatMap Prod.snd).toFinset
  let maxPosLen := allFactors.sup fun pf => pf.1.length
  let maxTupEnc := allFactors.sup fun pf => (encList (encList encUnary) pf.2).length
  obtain ⟨hVle, hpool_card⟩ := greedyWeakenReplPool_bounds tables K
  have hKcs : (encList encMultiConstraint K.constraints).length ≤ S := by
    change _ ≤ (encMultiSortedCSP K).length
    enc_len [encMultiSortedCSP_apply]
  have hKelem (c : MultiConstraint) (hc : c ∈ K.constraints) : (encMultiConstraint c).length ≤ S :=
    (SizedListEncoding.length_elem_le (encL := encList encMultiConstraint)
      K.constraints c hc).trans hKcs
  have hJlen : J.constraints.length ≤ S + allFactors.card * (S + 2) ^ maxPosLen := by
    have hKlen := (length_le_length_encList encMultiConstraint K.constraints).trans hKcs
    rcases hJ.2.2.1 with heq | hnd
    · rw [heq]
      omega
    · rw [← List.toFinset_card_of_nodup hnd]
      have hsub : J.constraints.toFinset ⊆
          K.constraints.toFinset ∪ greedyWeakenReplPool tables (greedyWeakenVars K) :=
        fun c hc => (hJ.2.2.2 c (List.mem_toFinset.mp hc)).elim
          (fun h => Finset.mem_union_left _ (List.mem_toFinset.mpr h))
          (Finset.mem_union_right _)
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        ((Nat.add_le_add (List.toFinset_card_le _) hpool_card).trans (Nat.add_le_add_right hKlen _))
  have hJelem (c : MultiConstraint) (hc : c ∈ J.constraints) :
      (encMultiConstraint c).length ≤ S + 2 * (maxPosLen * (2 * S + 1)) + maxTupEnc + 1 := by
    rcases hJ.2.2.2 c hc with hcK | hcP
    · have := hKelem c hcK
      omega
    · obtain ⟨pf, hpf, hcI⟩ := Finset.mem_biUnion.mp hcP
      obtain ⟨_, hsc, rfl⟩ := Finset.mem_image.mp hcI
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hsc
      have hsc_len : (encList encUnary (List.ofFn f)).length ≤ maxPosLen * (2 * S + 1) :=
        length_encList_unary_le
          ((List.length_ofFn (f := f)).le.trans (Finset.le_sup (f := fun pf => pf.1.length) hpf))
          fun x hx => let ⟨i, hi⟩ := List.mem_ofFn.mp hx
            hi ▸ hVle _ (Fintype.mem_piFinset.mp hf i)
      have htu_len : (encList (encList encUnary) pf.2).length ≤ maxTupEnc :=
        Finset.le_sup (f := fun pf => (encList (encList encUnary) pf.2).length) hpf
      enc_len [encMultiConstraint_apply]
  have hJcs := length_encList_le_mul encMultiConstraint hJlen hJelem
  have h1 := hJ.1
  have h2 := hJ.2.1
  have hpre : (encMultiSortedCSP J).length ≤
      S + (encList encMultiConstraint J.constraints).length := by
    change _ ≤ (encMultiSortedCSP K).length + _
    enc_len [encMultiSortedCSP_apply, h1, h2]
  exact hpre.trans (Nat.add_le_add_left hJcs S)

/-- Polynomial-time certificate for `greedyWeaken` via `ComputableInPolyTime.foldlWith_inv` with
the deduplicated weakening-pool constraint bound. -/
theorem computableInPolyTime_greedyWeaken (d r_max : ℕ) (tables : TemplateTables)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiPrimeCoset) × MultiSortedCSP =>
        greedyWeaken d r_max tables recM p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP)
      encMultiSortedCSP := by
  have _ := (computableInPolyTime_defectCard d r_max).1
  have hstep := computableInPolyTime_greedyWeakenStep d r_max tables hM
  have hinv := greedyWeakenStep_and_pass_inv d r_max tables recM
  have hpoly_size {γ : Type} (encIn : γ ↪ List Bool) (getK : γ → MultiSortedCSP)
      (hget : ComputableInPolyTime getK encIn encMultiSortedCSP) :
      PolyBounded (fun x => (encIn x).length)
        (fun x => greedyWeakenSizeBound tables (encMultiSortedCSP (getK x)).length) := by
    have hS := hget.polyBounded_length
    growth_poly [greedyWeakenSizeBound]
  have hpass : ComputableInPolyTime
      (fun p : ((MultiLinearQuot × MultiPrimeCoset) × MultiSortedCSP) × ℕ =>
        greedyWeakenPass d r_max tables recM p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP) encUnary)
      encMultiSortedCSP := by
    unfold greedyWeakenPass
    exact ComputableInPolyTime.foldlWith_inv
      (encIn := encProd (encProd (encProd encMultiLinearQuot encMultiPrimeCoset)
        encMultiSortedCSP) encUnary)
      (encP := encProd encMultiLinearQuot encMultiPrimeCoset)
      (encA := encMultiConstraint) (encL := encList encMultiConstraint)
      (encB := encMultiSortedCSP)
      (par := fun p => p.1.1)
      (list := fun p => p.1.2.constraints.filter fun c => decide (defectCard d r_max p.1.2 c = p.2))
      (init := fun p => p.1.2)
      (step := fun qb J c => greedyWeakenStep d r_max tables recM qb.1 qb.2 J c)
      (by polytime) (by polytime) (by polytime) hstep
      (fun p acc => GreedyWeakenInv tables p.1.2 acc)
      (fun _ => ⟨rfl, rfl, Or.inl rfl, fun _ h => Or.inl h⟩)
      (fun _ _ c hc hacc => (hinv _ _ _).1 _ c hacc fun x hx =>
        List.mem_toFinset.mpr (List.mem_cons_of_mem 0
          (List.mem_flatMap.mpr ⟨c, List.mem_of_mem_filter hc, hx⟩)))
      (hpoly_size _ (fun p => p.1.2) (by polytime))
      (fun p acc hacc => length_encMultiSortedCSP_of_greedyWeakenInv tables p.1.2 acc hacc)
  unfold greedyWeaken
  exact ComputableInPolyTime.foldlWith_inv
    (encIn := encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP)
    (encP := encProd encMultiLinearQuot encMultiPrimeCoset)
    (encA := encUnary) (encL := encList encUnary)
    (encB := encMultiSortedCSP)
    (par := Prod.fst)
    (list := fun _ => (List.range (d ^ r_max)).reverse.map (· + 1))
    (init := Prod.snd)
    (step := fun qb J h => greedyWeakenPass d r_max tables recM qb.1 qb.2 J h)
    (by polytime) (ComputableInPolyTime.const _) (by polytime) hpass
    (fun p acc => GreedyWeakenInv tables p.2 acc)
    (fun _ => ⟨rfl, rfl, Or.inl rfl, fun _ h => Or.inl h⟩)
    (fun _ _ h _ hacc => (hinv _ _ _).2 _ h hacc)
    (hpoly_size _ Prod.snd (by polytime))
    (fun p acc hacc => length_encMultiSortedCSP_of_greedyWeakenInv tables p.2 acc hacc)

/-- Polynomial-time certificate for `case4bCut` and `case4cCut`. -/
theorem computableInPolyTime_case4b_and_case4c (d : ℕ)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiPrimeCoset) × MultiSortedCSP =>
        case4bCut d recM p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP)
      encOptMultiPrimeCoset ∧
    ComputableInPolyTime
      (fun p : ((MultiLinearQuot × MultiPrimeCoset) × MultiSortedCSP) × ℕ =>
        case4cCut d recM p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP) encUnary)
      encOptMultiPrimeCoset := by
  have hfp : ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiSortedCSP) × List ℕ =>
        framePointPasses recM p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiLinearQuot encMultiSortedCSP) (encList encNat)) encBool := by
    have _ := hM
    polytime [framePointPasses, restrictToFibre]
  have _ := hfp
  have _ := computableInPolyTime_evalFramePoint
  have _ := computableInPolyTime_multiPrimePivotCut
  have _ := computableInPolyTime_multiPrimeAffineHull
  have _ := computableInPolyTime_canonDom d
  have _ := computableInPolyTime_pinChild d
  have _ := Cslib.FieldOps.zmodBinOps_isPolyTime.zero_pt
  have _ := Cslib.FieldOps.zmodBinOps_isPolyTime.inv_pt
  constructor
  · unfold case4bCut
    simp_rw [Nat.min_comm _ d]
    option_match_to_elim
    polytime
  · unfold case4cCut
    option_match_to_elim
    polytime

/-- Polynomial-time certificate for one round of `linearStep`. -/
theorem computableInPolyTime_linearStep (d r_max : ℕ) (tables : TemplateTables)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime
      (fun p : (MultiSortedCSP × MultiLinearQuot) × Option (Bool × MultiPrimeCoset) =>
        linearStep d r_max tables recM p.1.1 p.1.2 p.2)
      (encProd encSolverInput encLinearLoopState) encLinearLoopState := by
  have _ := computableInPolyTime_allFramePass d r_max tables hM
  have _ := computableInPolyTime_greedyWeaken d r_max tables hM
  have _ := MultiPrimeCoset.computableInPolyTime_witness
  have _ := computableInPolyTime_evalFramePoint
  have _ := computableInPolyTime_shiftBlockOrigin
  have _ := computableInPolyTime_pinGuard d
  have _ := computableInPolyTime_case4b_and_case4c d hM
  have _ : ComputableInPolyTime
      (fun p : (MultiLinearQuot × MultiPrimeCoset) × MultiSortedCSP =>
        shiftOriginToFailingFrame recM p.1.1 p.1.2 p.2)
      (encProd (encProd encMultiLinearQuot encMultiPrimeCoset) encMultiSortedCSP)
      encMultiPrimeCoset := by
    unfold shiftOriginToFailingFrame
    option_match_to_elim
    polytime
  have hfalse : ComputableInPolyTime
      (fun p : (MultiSortedCSP × MultiLinearQuot) × MultiPrimeCoset =>
        linearStep d r_max tables recM p.1.1 p.1.2 (some (false, p.2)))
      (encProd encSolverInput encMultiPrimeCoset) encLinearLoopState := by
    unfold linearStep
    option_match_to_elim
    polytime
  have hsome : ComputableInPolyTime
      (fun p : (MultiSortedCSP × MultiLinearQuot) × (Bool × MultiPrimeCoset) =>
        linearStep d r_max tables recM p.1.1 p.1.2 (some p.2))
      (encProd encSolverInput (encProd encBool encMultiPrimeCoset)) encLinearLoopState := by
    refine (ComputableInPolyTime.ite
      (c := fun p : (MultiSortedCSP × MultiLinearQuot) × (Bool × MultiPrimeCoset) => p.2.1)
      (f := fun p => some p.2)
      (by polytime)
      (by polytime)
      (hfalse.comp (by polytime : ComputableInPolyTime
        (fun p : (MultiSortedCSP × MultiLinearQuot) × (Bool × MultiPrimeCoset) => (p.1, p.2.2))
        _ _))).of_enc_eq ?_
    rintro ⟨⟨_, _⟩, ⟨_ | _, _⟩⟩ <;> rfl
  have hbody : ComputableInPolyTime
      (fun p : ((MultiSortedCSP × MultiLinearQuot) × Option (Bool × MultiPrimeCoset)) ×
        (Bool × MultiPrimeCoset) =>
        linearStep d r_max tables recM p.1.1.1 p.1.1.2 (some p.2))
      (encProd (encProd encSolverInput encLinearLoopState) (encProd encBool encMultiPrimeCoset))
      encLinearLoopState :=
    hsome.comp
      (((ComputableInPolyTime.fst encSolverInput encLinearLoopState).comp
          (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  refine (ComputableInPolyTime.optionElimWithInput
    (encC := encLinearLoopState)
    (body := fun p s => linearStep d r_max tables recM p.1.1 p.1.2 (some s))
    (ComputableInPolyTime.snd encSolverInput encLinearLoopState)
    (ComputableInPolyTime.const none)
    hbody).of_enc_eq ?_
  rintro ⟨⟨_, _⟩, _ | _⟩ <;> rfl

/-- Uniform upper bound on `p - 1 + 1` across all moduli stored in `tables.linearTable`. -/
def linearLoopPrimeBound (tables : TemplateTables) : ℕ :=
  (tables.linearTable.flatMap fun e => e.2.map Prod.fst).toFinset.sup fun p => p - 1 + 1

/-- Polynomial upper bound (in `Q = B.moduli.length`) on `(encMultiPrimeCoset B).length` when `B`
is well-formed and satisfies `cosetEntriesLt P B`. -/
def multiPrimeCosetSizeBound (P Q : ℕ) : ℕ :=
  let M := (encNat P).length
  let blk := 2 * M + 2 * (Q * (2 * Q + 1)) +
    (4 * Q + 4 + (Q + 2) * (2 * (Q * (2 * M + 1)) + 1)) + 4
  2 * (Q * (2 * M + 1)) + Q * (2 * blk + 1) + 4

/-- Replacing the coset of prime block `p` preserves `MultiPrimeCoset.WellFormed m` and
`cosetEntriesLt P` when the replacement coset is well-formed and has all entries `< P`. -/
theorem mapPrimeBlock_wellFormed_and_entriesLt {P p : ℕ} {m : List ℕ} {B : MultiPrimeCoset}
    (f : PrimeCosetBlock → Cslib.FieldOps.AffineCoset ℕ)
    (hB : B.WellFormed m ∧ cosetEntriesLt P B)
    (hf : ∀ b ∈ B.blocks, b.prime = p →
      (f b).WellFormed b.coords.length ∧ (f b).EntriesSatisfy (· < P)) :
    let B' : MultiPrimeCoset :=
      ⟨B.moduli, B.blocks.map fun b => if b.prime == p then ⟨b.prime, b.coords, f b⟩ else b⟩
    B'.WellFormed m ∧ cosetEntriesLt P B' := by
  have hblk : ∀ b ∈ B.blocks,
      let b' : PrimeCosetBlock := if b.prime == p then ⟨b.prime, b.coords, f b⟩ else b
      (b'.coords = coordsOf m b'.prime ∧ b'.coset.WellFormed b'.coords.length) ∧
        (b'.prime ≤ P ∧ b'.coset.EntriesSatisfy (· < P)) := by
    intro b hb
    by_cases hp : b.prime = p
    · simp only [hp, beq_self_eq_true, ↓reduceIte]
      exact ⟨⟨hp ▸ (hB.1.2.2 b hb).1, (hf b hb hp).1⟩, hp ▸ (hB.2 b hb).1, (hf b hb hp).2⟩
    · simp only [beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hB.1.2.2 b hb, hB.2 b hb⟩
  refine ⟨⟨hB.1.1, ?_, fun _ hb' => ?_⟩, fun _ hb' => ?_⟩
  · rw [List.map_map, ← hB.1.2.1]
    refine List.map_congr_left fun b _ => ?_
    dsimp only [Function.comp_apply]
    split_ifs <;> rfl
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    exact (hblk b hb).1
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    exact (hblk b hb).2

/-- One iteration of `linearStep` preserves well-formedness over `coordModuli q_min` and
`cosetEntriesLt P` whenever every modulus `p ∈ coordModuli q_min` satisfies `p - 1 + 1 ≤ P`. -/
theorem linearStep_wellFormed_and_entriesLt (d r_max P : ℕ) (tables : TemplateTables)
    (recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset)
    (K : MultiSortedCSP) (q_min : MultiLinearQuot)
    (hm : ∀ p ∈ coordModuli q_min, p - 1 + 1 ≤ P)
    {s : Option (Bool × MultiPrimeCoset)}
    (hs : ∀ flag B, s = some (flag, B) →
      B.WellFormed (coordModuli q_min) ∧ cosetEntriesLt P B) :
    ∀ flag B, linearStep d r_max tables recM K q_min s = some (flag, B) →
      B.WellFormed (coordModuli q_min) ∧ cosetEntriesLt P B := by
  rcases s with _ | ⟨false | true, B⟩
  · rintro _ _ ⟨⟩
  · intro flag B' hstep
    have hB := hs false B rfl
    have hmod_lt {C : MultiPrimeCoset} {b : PrimeCosetBlock}
        (hC : C.WellFormed (coordModuli q_min)) (hb : b ∈ C.blocks) {a : ℕ} :
        a % (b.prime - 1 + 1) < P :=
      (Nat.mod_lt a (by omega)).trans_le
        (hm b.prime (List.mem_dedup.mp (hC.2.1 ▸ List.mem_map_of_mem hb)))
    unfold linearStep at hstep
    dsimp only at hstep
    split_ifs at hstep
    · cases hstep
      exact hB
    · obtain ⟨B'', hnext, hpair⟩ := Option.map_eq_some_iff.mp hstep
      cases hpair
      set J := greedyWeaken d r_max tables recM q_min B K
      set B_sh := shiftOriginToFailingFrame recM q_min B J
      have hBsh : B_sh.WellFormed (coordModuli q_min) ∧ cosetEntriesLt P B_sh := by
        dsimp only [B_sh, shiftOriginToFailingFrame]
        split_ifs
        · exact hB
        · cases _ : B.blocks.findSome? _ with
          | none => exact hB
          | some _ =>
            exact mapPrimeBlock_wellFormed_and_entriesLt _ hB fun b hb hp =>
              ⟨⟨rfl, by simp, (hB.1.2.2 b hb).2.2.2.1, (hB.1.2.2 b hb).2.2.2.2⟩,
                fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, he⟩ => he ▸ hp ▸ hmod_lt hB.1 hb,
                (hB.2 b hb).2.2⟩
      have h4b {C'} (h : case4bCut d recM q_min B_sh J = some C') :
          C'.WellFormed (coordModuli q_min) ∧ cosetEntriesLt P C' := by
        unfold case4bCut at h
        dsimp only at h
        split at h
        · cases h
        · cases h
          refine mapPrimeBlock_wellFormed_and_entriesLt _ hBsh fun b hb hp => ?_
          refine ⟨⟨rfl, by simp, by simp, fun _ hr =>
              (List.mem_map.mp hr).elim fun _ ⟨_, he⟩ => he ▸ by split_ifs <;> simp⟩,
            fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, he⟩ => he ▸ hp ▸ hmod_lt hBsh.1 hb,
            fun _ hr _ hv => ?_⟩
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
          split_ifs at hv
          · rw [(List.mem_replicate.mp hv).2]
            exact Nat.zero_lt_of_lt (hmod_lt hBsh.1 hb (a := 0))
          · exact (List.mem_map.mp hv).elim fun _ ⟨_, he⟩ => he ▸ hp ▸ hmod_lt hBsh.1 hb
      split at hnext
      · exact h4b hnext
      · split_ifs at hnext
        · unfold case4cCut at hnext
          dsimp only at hnext
          split at hnext
          · cases hnext
          · exact ⟨hBsh.1.1 ▸ MultiPrimeCoset.wellFormed_solveLinear _ hnext,
              cosetEntriesLt_solveLinear (fun _ hp => hm _ (hBsh.1.1 ▸ hp)) hnext⟩
        · exact h4b hnext
  · rintro _ _ ⟨⟩
    exact hs true B rfl

/-- Every well-formed `MultiPrimeCoset` over `m` satisfying `cosetEntriesLt P B` has encoded length
at most `multiPrimeCosetSizeBound P m.length`. -/
theorem length_encMultiPrimeCoset_of_entriesLt {P : ℕ} {m : List ℕ} {B : MultiPrimeCoset}
    (hwf : B.WellFormed m) (hent : cosetEntriesLt P B) :
    (encMultiPrimeCoset B).length ≤ multiPrimeCosetSizeBound P m.length := by
  set M := (encNat P).length
  set Q := m.length
  set blk := 2 * M + 2 * (Q * (2 * Q + 1)) +
    (4 * Q + 4 + (Q + 2) * (2 * (Q * (2 * M + 1)) + 1)) + 4
  have hmod_len : (encList encNat B.moduli).length ≤ Q * (2 * M + 1) :=
    length_encList_le_mul encNat (by rw [hwf.1]) fun q hq => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hwf.2.1 ▸ List.mem_dedup.mpr (hwf.1 ▸ hq))
      exact length_encNat_mono (hent b hb).1
  have hblen : B.blocks.length ≤ Q := by
    have := congrArg List.length hwf.2.1
    rw [List.length_map] at this
    exact this.le.trans (List.dedup_sublist m).length_le
  have hblks_len : (encList encPrimeCosetBlock B.blocks).length ≤ Q * (2 * blk + 1) :=
    length_encList_le_mul encPrimeCosetBlock hblen fun b hb => by
      have hcr := (hwf.2.2 b hb).1
      have hclen : b.coords.length ≤ Q := by
        rw [hcr, coordsOf]
        exact List.filter_sublist.length_le.trans (by rw [List.length_range])
      have hcle : (encList encUnary b.coords).length ≤ Q * (2 * Q + 1) :=
        length_encList_unary_le hclen fun _ hk => by
          rw [hcr, coordsOf] at hk
          exact (List.mem_range.mp (List.mem_of_mem_filter hk)).le
      have hcos : (Cslib.FieldOps.encAffineCoset encNat b.coset).length ≤
          4 * Q + 4 + (Q + 2) * (2 * (Q * (2 * M + 1)) + 1) := by
        have h0 := Cslib.FieldOps.length_encAffineCoset_le (M := M) encNat (hwf.2.2 b hb).2
          ⟨fun _ hv => length_encNat_mono ((hent b hb).2.1 _ hv).le,
            fun _ hr _ hv => length_encNat_mono ((hent b hb).2.2 _ hr _ hv).le⟩
        have h1 := Nat.mul_le_mul_right (2 * M + 1) hclen
        have h2 := Nat.mul_le_mul (Nat.add_le_add_right hclen 2)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1)
        omega
      have hpr : (encNat b.prime).length ≤ M := length_encNat_mono (hent b hb).1
      enc_len [encPrimeCosetBlock_apply, blk]
  have hbound : multiPrimeCosetSizeBound P Q =
      2 * (Q * (2 * M + 1)) + Q * (2 * blk + 1) + 4 := rfl
  enc_len [encMultiPrimeCoset_apply, hbound]

/-- Polynomial-time certificate for `linearLoop` via `ComputableInPolyTime.iterateWith_spec` with
fixed `B.moduli` and uniform `< P := linearLoopPrimeBound tables` entry bounds on
`MultiPrimeCoset`. -/
theorem computableInPolyTime_linearLoop (d r_max : ℕ) (tables : TemplateTables)
    {recM : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime
      (fun p : MultiSortedCSP × MultiLinearQuot => linearLoop d r_max tables recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset := by
  let P := linearLoopPrimeBound tables
  let qm (p : MultiSortedCSP × MultiLinearQuot) := buildMinLinearQuot d tables p.1
  let inv (p : MultiSortedCSP × MultiLinearQuot) (_ : ℕ) (s : Option (Bool × MultiPrimeCoset)) :=
    ∀ flag B, s = some (flag, B) → B.WellFormed (coordModuli (qm p)) ∧ cosetEntriesLt P B
  have hmod_le (K : MultiSortedCSP) {p : ℕ}
      (hp : p ∈ coordModuli (buildMinLinearQuot d tables K)) : p - 1 + 1 ≤ P := by
    simp only [coordModuli, buildMinLinearQuot, List.mem_map, List.mem_flatMap,
      List.mem_range] at hp
    obtain ⟨_, ⟨_, _, hc⟩, rfl⟩ := hp
    split at hc
    · cases hc
    · rename_i _ hf
      obtain ⟨⟨q, tbl⟩, hqt, rfl⟩ := List.mem_map.mp hc
      exact Finset.le_sup (f := fun p => p - 1 + 1) <| List.mem_toFinset.mpr <|
        List.mem_flatMap.mpr ⟨(_, _), List.mem_of_lookup_eq_some hf,
          List.mem_map.mpr ⟨(q, tbl), hqt, rfl⟩⟩
  have _ := (computableInPolyTime_tableHelpers d r_max tables).2.2.1
  have _ := computableInPolyTime_solveMultiLinear
  have _ := computableInPolyTime_multiPrimeLinearProject d
  have hloop : ComputableInPolyTime
      (fun p : MultiSortedCSP × MultiLinearQuot =>
        (linearStep d r_max tables recM p.1 (qm p))^[(qm p).length + 1]
          ((solveMultiLinear p.1 (qm p)).map (false, ·)))
      encSolverInput encLinearLoopState := by
    refine (ComputableInPolyTime.iterateWith_spec
      (par := fun p => (p.1, qm p)) (count := fun p => (qm p).length + 1)
      (init := fun p => (solveMultiLinear p.1 (qm p)).map (false, ·))
      (step := fun km s => linearStep d r_max tables recM km.1 km.2 s)
      (by polytime) (by polytime) (by polytime)
      (computableInPolyTime_linearStep d r_max tables hM)
      inv ?_ (fun p _ _ _ hst => linearStep_wellFormed_and_entriesLt d r_max P tables recM
        p.1 (qm p) (fun _ hp => hmod_le p.1 hp) hst)
      (size := fun p => multiPrimeCosetSizeBound P (qm p).length + 6) ?_ ?_).1
    · intro p _ B hinit
      obtain ⟨B₀, hs, hpair⟩ := Option.map_eq_some_iff.mp hinit
      cases hpair
      exact ⟨MultiPrimeCoset.wellFormed_solveLinear _ hs,
        cosetEntriesLt_solveLinear (fun _ hp => hmod_le p.1 hp) hs⟩
    · have _ : PolyBounded (fun p : MultiSortedCSP × MultiLinearQuot => (encSolverInput p).length)
          (fun p => (qm p).length) :=
        (by polytime :
          ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => (qm p).length)
            encSolverInput encUnary).polyBounded
      growth_poly [multiPrimeCosetSizeBound]
    · rintro p _ (_ | ⟨flag, B⟩) _ hst
      · simp only [encLinearLoopState, encSilentOption_none, List.length_nil, Nat.zero_le]
      · obtain ⟨hwf, hent⟩ := hst flag B rfl
        have hlen := length_encMultiPrimeCoset_of_entriesLt hwf hent
        rw [coordModuli, List.length_map] at hlen
        enc_len [encLinearLoopState]
  have _ := hloop
  unfold linearLoop
  dsimp only
  refine (ComputableInPolyTime.optionElimWithInput
    (encC := encOptMultiPrimeCoset)
    (body := fun p s => if s.1 then multiPrimeLinearProject d p.1 (qm p) p.2 s.2 else none)
    hloop (ComputableInPolyTime.const none) (by polytime)).of_enc_eq fun p => ?_
  cases _ : solveMultiLinear p.1 (qm p) with
  | none =>
    simp only [qm, Option.map_none, Option.elim_none,
      Function.iterate_fixed (f := linearStep d r_max tables recM p.1 (qm p)) (x := none) rfl]
  | some B₀ =>
    cases hst : (linearStep d r_max tables recM p.1 (qm p))^[(qm p).length + 1]
        (some (false, B₀)) with
    | none => simp only [qm, Option.map_some, hst, Option.elim_none]
    | some s => rcases s with ⟨_ | _, _⟩ <;> simp [qm, hst]

/-- Uniform multi-tape polynomial-time certificate for `stepBody` given lower-rank oracle
certificates `hM` and `hH`. -/
theorem computableInPolyTime_stepBody (d r_max : ℕ) (tables : TemplateTables)
    {recM recH : MultiSortedCSP → MultiLinearQuot → Option MultiPrimeCoset}
    (hM : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recM p.1 p.2)
      encSolverInput encOptMultiPrimeCoset)
    (hH : ComputableInPolyTime (fun p : MultiSortedCSP × MultiLinearQuot => recH p.1 p.2)
      encSolverInput encOptMultiPrimeCoset) :
    ComputableInPolyTime
      (fun p : MultiSortedCSP × MultiLinearQuot => stepBody d r_max tables recM recH p.1 p.2)
      encSolverInput encOptMultiPrimeCoset := by
  have _ := computableInPolyTime_outerLoop d r_max tables hM hH
  have _ := (computableInPolyTime_defectCard d r_max).2
  have _ := computableInPolyTime_solveMultiLinear
  have _ := (computableInPolyTime_tableHelpers d r_max tables).1
  have _ := computableInPolyTime_linearLoop d r_max tables hM
  unfold stepBody
  option_match_to_elim
  polytime

public section

/-! ### Public cross-module polynomial-time certificate -/

/-- Uniform multi-tape polynomial-time certificate for `computeLinearImage d r_max tables M H` for
all fixed template ranks `(M, H)`, by nested induction on `(M, H)` (from
`computableInPolyTime_stepBody`, `computableInPolyTime_solveMultiLinear`, and
`computableInPolyTime_defectCard`). -/
theorem computableInPolyTime_computeLinearImage (d r_max : ℕ) (tables : TemplateTables) :
    ∀ M H : ℕ,
      ComputableInPolyTime
        (fun p : MultiSortedCSP × MultiLinearQuot => computeLinearImage d r_max tables M H p.1 p.2)
        encSolverInput encOptMultiPrimeCoset := by
  have hfull := (computableInPolyTime_defectCard d r_max).2
  have hbase : ComputableInPolyTime
      (fun p : MultiSortedCSP × MultiLinearQuot =>
        if p.1.isLocallyNonempty && isAllFull d r_max p.1 then
          solveMultiLinear ⟨p.1.numVars, p.1.domains, []⟩ p.2
        else none)
      encSolverInput encOptMultiPrimeCoset := by
    have _ := computableInPolyTime_solveMultiLinear
    have _ := hfull
    polytime
  intro M
  induction M with
  | zero =>
    intro _
    simpa only [computeLinearImage] using hbase
  | succ M ihM =>
    cases M with
    | zero =>
      intro _
      simpa only [Nat.zero_add, computeLinearImage] using hbase
    | succ M' =>
      intro H
      induction H with
      | zero =>
        simpa only [Nat.add_assoc, computeLinearImage] using hbase
      | succ H' ihH =>
        have hstep := computableInPolyTime_stepBody d r_max tables (ihM (max 1 (d ^ r_max))) ihH
        have _ := computableInPolyTime_solveMultiLinear
        have _ := hfull
        have _ := hstep
        have heq : (fun p : MultiSortedCSP × MultiLinearQuot =>
            computeLinearImage d r_max tables (M' + 1 + 1) (H' + 1) p.1 p.2) =
          fun p =>
            if !p.1.isLocallyNonempty then none
            else if isAllFull d r_max p.1 then solveMultiLinear ⟨p.1.numVars, p.1.domains, []⟩ p.2
            else stepBody d r_max tables
              (computeLinearImage d r_max tables (M' + 1) (max 1 (d ^ r_max)))
              (computeLinearImage d r_max tables (M' + 2) H') p.1 p.2 := by
          funext p; rw [show M' + 1 + 1 = M' + 2 from rfl, computeLinearImage]
        rw [heq]
        polytime

end

end Cslib.Complexity.FinCSP.ZhukSolver
