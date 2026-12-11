/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile.Algebra
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.RealizePPT

/-!
# Heavy-variable detection and single-variable restriction on sparse `𝔽₂` systems

This module implements the heavy-variable finder and single-variable Boolean restriction operations
from §5.5 (pp. 38–39) of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] over
the canonical sparse `𝔽₂` monomial-list representation from `SparsePolyCompile.Algebra`.

## Main definitions

* `Cslib.Complexity.equationVars`, `Cslib.Complexity.varDegree`, `Cslib.Complexity.findHeavyVar`:
  equation variable support, variable incidence degree, and heavy-variable finder.
* `Cslib.Complexity.restrictEquation`, `Cslib.Complexity.restrictSystem`: single-variable Boolean
  substitution on sparse `𝔽₂` equations and systems.

## Main results

* `Cslib.Complexity.mem_equationVars`, `Cslib.Complexity.length_equationVars_le`: variable scope
  membership and size bound.
* `Cslib.Complexity.findHeavyVar_eq_some_iff`, `Cslib.Complexity.findHeavyVar_eq_none_iff`:
  heavy-variable finder specifications.
* `Cslib.Complexity.exists_sublist_of_mem_restrictEquation`,
  `Cslib.Complexity.isCanonicalEquation_restrictEquation`,
  `Cslib.Complexity.length_mem_restrictEquation_le`, `Cslib.Complexity.length_restrictEquation_le`,
  `Cslib.Complexity.not_mem_of_mem_restrictEquation`,
  `Cslib.Complexity.evalMonomialList_restrictEquation`, `Cslib.Complexity.length_restrictSystem`,
  `Cslib.Complexity.evalSystem_restrictSystem`: structural and semantic specs for restriction.
* `Cslib.Complexity.computableInPolyTime_equationVars`,
  `Cslib.Complexity.computableInPolyTime_varDegree`,
  `Cslib.Complexity.computableInPolyTime_findHeavyVar`,
  `Cslib.Complexity.computableInPolyTime_restrictEquation`,
  `Cslib.Complexity.computableInPolyTime_restrictSystem`: plain `ComputableInPolyTime` witnesses.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.5 (pp. 38–39).
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM
open scoped List

/-! ### 1. Heavy-Variable Finder and Variable Restriction Definitions -/

/-- Canonical duplicate-free variable scope of an equation `eq`. -/
@[expose] def equationVars (eq : List (List ℕ)) : List ℕ := sortDedup eq.flatten

/-- Incidence degree of variable `v` in `sys`: number of equation scopes containing `v`. -/
@[expose] def varDegree (v : ℕ) (sys : List (List (List ℕ))) : ℕ :=
  sys.countP fun eq => decide (v ∈ equationVars eq)

/-- First variable `v < n` with `varDegree v sys > b₀`, or `none` if none exists (§5.5, p. 38). -/
@[expose] def findHeavyVar (n b₀ : ℕ) (sys : List (List (List ℕ))) : Option ℕ :=
  (List.range n).find? fun v => decide (b₀ < varDegree v sys)

/-- Substitute `x_v = val` into `eq` over `𝔽₂`, dropping monomials containing `v` when
`val = false` and erasing `v` then cancelling mod-2 duplicates when `val = true` (§5.5, p. 38). -/
@[expose] def restrictEquation (v : ℕ) (val : Bool) (eq : List (List ℕ)) : List (List ℕ) :=
  if val then reduceEquation (eq.map fun m => m.filter fun u => decide (u ≠ v))
  else eq.filter fun m => !decide (v ∈ m)

/-- Substitute `x_v = val` across every equation of a sparse `𝔽₂` system. -/
@[expose] def restrictSystem (v : ℕ) (val : Bool) (sys : List (List (List ℕ))) :
    List (List (List ℕ)) :=
  sys.map (restrictEquation v val)

/-! ### 2. Structural and Semantic Specifications -/

/-- A variable lies in `equationVars eq` iff it occurs in some monomial of `eq`. -/
@[simp] theorem mem_equationVars {eq : List (List ℕ)} {v : ℕ} :
    v ∈ equationVars eq ↔ ∃ m ∈ eq, v ∈ m := by
  simp only [equationVars, mem_sortDedup, List.mem_flatten]

/-- A scope has at most as many variables as the monomials of the equation have entries: at most
`k * eq.length` for monomials of degree at most `k`. -/
theorem length_equationVars_le {k : ℕ} {eq : List (List ℕ)} (hk : ∀ m ∈ eq, m.length ≤ k) :
    (equationVars eq).length ≤ k * eq.length := by
  refine (length_sortDedup_le _).trans ?_
  rw [List.length_flatten, mul_comm]
  exact List.sum_map_le_length_mul hk

/-- `findHeavyVar n b₀ sys = some v` iff `v < n` is minimal with `varDegree v sys > b₀`. -/
theorem findHeavyVar_eq_some_iff {n b₀ : ℕ} {sys : List (List (List ℕ))} {v : ℕ} :
    findHeavyVar n b₀ sys = some v ↔
      v < n ∧ b₀ < varDegree v sys ∧ ∀ u < v, varDegree u sys ≤ b₀ := by
  rw [findHeavyVar, List.find?_eq_some_iff_append]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨hgt, xs, ys, hr, hmin⟩
    have hv_mem : v ∈ List.range n := hr ▸ List.mem_append_right _ List.mem_cons_self
    refine ⟨List.mem_range.mp hv_mem, hgt, fun u hu => hmin u ?_⟩
    have hu_mem : u ∈ List.range n := List.mem_range.mpr (lt_trans hu (List.mem_range.mp hv_mem))
    rw [hr, List.mem_append, List.mem_cons] at hu_mem
    rcases hu_mem with hux | rfl | huy
    · exact hux
    · exact absurd hu (lt_irrefl _)
    · have hp : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
      rw [hr, List.pairwise_append] at hp
      exact absurd (lt_trans hu ((List.pairwise_cons.mp hp.2.1).1 u huy)) (lt_irrefl _)
  · rintro ⟨hv, hgt, hmin⟩
    have hv' : v < (List.range n).length := by simpa only [List.length_range] using hv
    have hsplit : List.range n = List.range v ++ v :: (List.range n).drop (v + 1) := by
      conv_lhs => rw [← List.take_append_drop v (List.range n), List.take_range,
        Nat.min_eq_left (Nat.le_of_lt hv), ← List.getElem_cons_drop hv', List.getElem_range]
    exact ⟨hgt, List.range v, (List.range n).drop (v + 1), hsplit,
      fun u hu => hmin u (List.mem_range.mp hu)⟩

/-- `findHeavyVar n b₀ sys = none` iff every `v < n` occurs in at most `b₀` equation scopes. -/
theorem findHeavyVar_eq_none_iff {n b₀ : ℕ} {sys : List (List (List ℕ))} :
    findHeavyVar n b₀ sys = none ↔ ∀ v < n, varDegree v sys ≤ b₀ := by
  rw [findHeavyVar, List.find?_eq_none]
  simp only [List.mem_range, Bool.not_eq_true, decide_eq_false_iff_not, not_lt]

/-- Every monomial in `restrictEquation v val eq` is a sublist of some monomial in `eq`. -/
theorem exists_sublist_of_mem_restrictEquation {v : ℕ} {val : Bool} {eq : List (List ℕ)}
    {m' : List ℕ} (hm' : m' ∈ restrictEquation v val eq) : ∃ m ∈ eq, m' <+ m := by
  unfold restrictEquation at hm'; cases val
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hm'
    exact ⟨m', hm'.1, List.Sublist.refl m'⟩
  · simp only [↓reduceIte] at hm'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (mem_of_mem_reduceEquation hm')
    exact ⟨m, hm, List.filter_sublist⟩

/-- `restrictEquation` preserves canonical sparse `𝔽₂` equations. -/
theorem isCanonicalEquation_restrictEquation {v : ℕ} {val : Bool} {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq) : IsCanonicalEquation (restrictEquation v val eq) := by
  refine ⟨?_, fun m' hm' => ?_⟩
  · unfold restrictEquation; cases val
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact heq.1.filter _
    · simp only [↓reduceIte]; exact nodup_reduceEquation _
  · obtain ⟨m, hm, hsub⟩ := exists_sublist_of_mem_restrictEquation hm'
    exact (heq.2 m hm).sublist hsub

/-- `restrictEquation` preserves any monomial degree bound `≤ k`. -/
theorem length_mem_restrictEquation_le {k v : ℕ} {val : Bool} {eq : List (List ℕ)}
    (hdeg : ∀ m ∈ eq, m.length ≤ k) {m' : List ℕ} (hm' : m' ∈ restrictEquation v val eq) :
    m'.length ≤ k := by
  obtain ⟨m, hm, hsub⟩ := exists_sublist_of_mem_restrictEquation hm'
  exact hsub.length_le.trans (hdeg m hm)

/-- `restrictEquation` never increases the number of monomials. -/
theorem length_restrictEquation_le (v : ℕ) (val : Bool) (eq : List (List ℕ)) :
    (restrictEquation v val eq).length ≤ eq.length := by
  unfold restrictEquation; cases val
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact List.length_filter_le _ _
  · simp only [↓reduceIte]
    exact (length_reduceEquation_le _).trans (by simp only [List.length_map, le_rfl])

/-- `restrictEquation v val eq` eliminates `v` from all output monomials. -/
theorem not_mem_of_mem_restrictEquation {v : ℕ} {val : Bool} {eq : List (List ℕ)} {m' : List ℕ}
    (hm' : m' ∈ restrictEquation v val eq) : v ∉ m' := by
  unfold restrictEquation at hm'; cases val
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not] at hm'
    exact hm'.2
  · simp only [↓reduceIte] at hm'
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp (mem_of_mem_reduceEquation hm')
    exact fun hvm => absurd rfl (of_decide_eq_true (List.mem_filter.mp hvm).2)

/-- **Exact variable-restriction semantics (§5.5, p. 38)**: evaluating `restrictEquation v val eq`
on `σ` agrees with evaluating `eq` on `Function.update σ v val`. -/
theorem evalMonomialList_restrictEquation (v : ℕ) (val : Bool) (eq : List (List ℕ))
    (σ : ℕ → Bool) :
    evalMonomialList (restrictEquation v val eq) σ =
      evalMonomialList eq (Function.update σ v val) := by
  unfold restrictEquation; cases val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction eq with
    | nil => rfl
    | cons m ms ih =>
      by_cases hvm : v ∈ m
      · have hall : m.all (Function.update σ v false) = false :=
          List.all_eq_false.mpr ⟨v, hvm, by simp only [Function.update_self, Bool.not_eq_true]⟩
        simp only [List.filter_cons, hvm, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, evalMonomialList_cons, hall, Bool.false_xor, ih]
      · have hall : m.all (Function.update σ v false) = m.all σ := by
          rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩ <;>
            simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hu hvm)] using h u hu
        simp only [List.filter_cons, hvm, decide_false, Bool.not_false, ↓reduceIte,
          evalMonomialList_cons, hall, ih]
  · simp only [↓reduceIte, evalMonomialList_reduceEquation]
    induction eq with
    | nil => rfl
    | cons m ms ih =>
      rw [List.map_cons, evalMonomialList_cons, evalMonomialList_cons, ih]
      congr 1; rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
      · by_cases huv : u = v
        · subst huv; simp only [Function.update_self]
        · simpa only [Function.update_of_ne huv] using
            h u (List.mem_filter.mpr ⟨hu, decide_eq_true huv⟩)
      · obtain ⟨hum, huv⟩ := List.mem_filter.mp hu
        simpa only [Function.update_of_ne (of_decide_eq_true huv)] using h u hum

/-- `restrictSystem` preserves the number of equations. -/
@[simp] theorem length_restrictSystem (v : ℕ) (val : Bool) (sys : List (List (List ℕ))) :
    (restrictSystem v val sys).length = sys.length :=
  List.length_map _

/-- **Exact system-level variable-restriction semantics**: evaluating `restrictSystem v val sys`
on `σ` agrees with evaluating `sys` on `Function.update σ v val`. -/
theorem evalSystem_restrictSystem (v : ℕ) (val : Bool) (sys : List (List (List ℕ)))
    (σ : ℕ → Bool) :
    evalSystem (restrictSystem v val sys) σ = evalSystem sys (Function.update σ v val) := by
  rw [Bool.eq_iff_iff, evalSystem_eq_true_iff, evalSystem_eq_true_iff]
  simp only [restrictSystem, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, evalMonomialList_restrictEquation]

/-! ### 3. Polynomial-Time Complexity Certificates -/

section PolyTime

open ComputableInPolyTime

/-- The variable scope `equationVars` of an equation is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_equationVars :
    ComputableInPolyTime equationVars encSparseEquation (encList encNat) :=
  computableInPolyTime_sortDedup.comp (ComputableInPolyTime.flatten encNat)

/-- Computing `varDegree v sys` (returned in unary) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_varDegree :
    ComputableInPolyTime (fun p : ℕ × List (List (List ℕ)) => varDegree p.1 p.2)
      (encProd encNat encSparseSystem) encUnary := by
  unfold varDegree; fun_prop

/-- Finding the first heavy variable `v < n` with `varDegree v sys > b₀` (`n` in unary, `b₀` in
binary, result in `encSilentOption encNat`) is polynomial-time. -/
theorem computableInPolyTime_findHeavyVar :
    ComputableInPolyTime
      (fun (((n, b), sys) : (ℕ × ℕ) × List (List (List ℕ))) => findHeavyVar n b sys)
      (encProd (encProd encUnary encNat) encSparseSystem) (encSilentOption encNat) := by
  have hfind : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List (List ℕ)) => findHeavyVar p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encSparseSystem) (encSilentOption encUnary) := by
    realize_ppt [findHeavyVar]
  have hmap : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List (List ℕ)) => (findHeavyVar p.1.1 p.1.2 p.2).map id)
      (encProd (encProd encUnary encNat) encSparseSystem) (encSilentOption encNat) := by
    realize_ppt
  exact hmap.of_enc_eq fun ⟨⟨_, _⟩, _⟩ => by simp only [Option.map_id, id_eq]

/-- Compositional `fun_prop` rule for `findHeavyVar`. -/
@[fun_prop]
theorem computableInPolyTime_findHeavyVar_apply {α : Type} {encIn : α ↪ List Bool}
    {fn fb : α → ℕ} {fsys : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hb : ComputableInPolyTime fb encIn encNat)
    (hsys : ComputableInPolyTime fsys encIn encSparseSystem) :
    ComputableInPolyTime (fun x => findHeavyVar (fn x) (fb x) (fsys x)) encIn
      (encSilentOption encNat) :=
  computableInPolyTime_findHeavyVar.comp ((hn.prod hb).prod hsys)

/-- Substituting `x_v = val` into a sparse `𝔽₂` equation (`restrictEquation`) is polynomial-time. -/
theorem computableInPolyTime_restrictEquation :
    ComputableInPolyTime
      (fun (((v, val), eq) : (ℕ × Bool) × List (List ℕ)) => restrictEquation v val eq)
      (encProd (encProd encNat encBool) encSparseEquation) encSparseEquation := by
  refine ComputableInPolyTime.of_enc_eq (f := fun p : (ℕ × Bool) × List (List ℕ) =>
    restrictEquation p.1.1 p.1.2 p.2) ?_ fun ⟨⟨_, _⟩, _⟩ => rfl
  unfold restrictEquation; fun_prop

/-- Compositional `fun_prop` rule for `restrictEquation`. -/
@[fun_prop]
theorem computableInPolyTime_restrictEquation_apply {α : Type} {encIn : α ↪ List Bool}
    {fv : α → ℕ} {fval : α → Bool} {feq : α → List (List ℕ)}
    (hv : ComputableInPolyTime fv encIn encNat)
    (hval : ComputableInPolyTime fval encIn encBool)
    (heq : ComputableInPolyTime feq encIn encSparseEquation) :
    ComputableInPolyTime (fun x => restrictEquation (fv x) (fval x) (feq x))
      encIn encSparseEquation :=
  computableInPolyTime_restrictEquation.comp ((hv.prod hval).prod heq)

/-- Substituting `x_v = val` across a sparse `𝔽₂` system (`restrictSystem`) is polynomial-time. -/
theorem computableInPolyTime_restrictSystem :
    ComputableInPolyTime
      (fun (((v, val), sys) : (ℕ × Bool) × List (List (List ℕ))) => restrictSystem v val sys)
      (encProd (encProd encNat encBool) encSparseSystem) encSparseSystem := by
  realize_ppt [restrictSystem]

/-- Compositional `fun_prop` rule for `restrictSystem`. -/
@[fun_prop]
theorem computableInPolyTime_restrictSystem_apply {α : Type} {encIn : α ↪ List Bool}
    {fv : α → ℕ} {fval : α → Bool} {fsys : α → List (List (List ℕ))}
    (hv : ComputableInPolyTime fv encIn encNat)
    (hval : ComputableInPolyTime fval encIn encBool)
    (hsys : ComputableInPolyTime fsys encIn encSparseSystem) :
    ComputableInPolyTime (fun x => restrictSystem (fv x) (fval x) (fsys x))
      encIn encSparseSystem :=
  computableInPolyTime_restrictSystem.comp ((hv.prod hval).prod hsys)

end PolyTime

end Cslib.Complexity
