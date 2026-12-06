/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.US
public import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
public import CslibFrontier.Computability.Complexity.Problems.USAT
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.PolyTime

/-!
# Unique-Solution Constraint Satisfaction for Finite Domains

For a fixed finite constraint language `(arity, sem)` over a finite domain `D` (in the framework
of [Chen2006CSP]), `Cslib.Complexity.UCSP arity sem` consists of the well-formed instances
`F : CSP Rel ℕ` admitting a unique satisfying assignment up to agreement on the occurring
variables `F.vars`, extending `Cslib.Complexity.USAT` [BlassGurevich1982] to arbitrary finite
domains under the framed binary-variable encoding `encCSP encRel encNat`.

Compiling each occurring variable `v` into `|D|` one-hot Boolean variables `|D| * v + a` and each
constraint into its fixed forbidden-tuple clauses gives a polynomial-time parsimonious reduction
on occurring variables from `UCSP arity sem` to `USAT`, placing `UCSP arity sem` in `US` (hence
in `DP`). When a single constant value `d₀ : D` satisfies every relation in the language, the
constant assignment `fun _ => d₀` always satisfies every well-formed instance, so non-uniqueness
reduces in polynomial time to `SAT` by adjoining a single clause forbidding the all-`d₀`
assignment, placing `UCSP arity sem` in `coNP`.

## Main definitions

* `Cslib.Complexity.UCSP`: well-formed finite-domain CSP instances with a unique satisfying
  assignment on occurring variables.

## Main results

* `Cslib.Complexity.UCSP.mem_iff`: membership characterization of `UCSP`.
* `Cslib.Complexity.UCSP.polyTimeReducible_USAT`: polynomial-time many-one reduction from
  `UCSP arity sem` to `USAT` for any fixed finite relation alphabet and finite domain.
* `Cslib.Complexity.UCSP.mem_US`: `UCSP arity sem ∈ US (encCSP encRel encNat)`.
* `Cslib.Complexity.UCSP.mem_DP`: `UCSP arity sem ∈ DP (encCSP encRel encNat)`.
* `Cslib.Complexity.UCSP.polyTimeReducible_compl_SAT_of_const`: when a constant `d₀ : D`
  preserves every relation, `(UCSP arity sem)ᶜ` reduces in polynomial time to `SAT`.
* `Cslib.Complexity.UCSP.mem_coNP_of_const`: under a common constant polymorphism,
  `UCSP arity sem ∈ coNP (encCSP encRel encNat)`.

## References

* [A. Blass, Y. Gurevich, *On the unique satisfiability problem*][BlassGurevich1982]
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The unique-solution constraint satisfaction problem for a fixed constraint language
`(arity, sem)` over domain `D`: well-formed instances admitting a satisfying assignment that is
unique on all occurring variables `F.vars`. -/
def UCSP {Rel D : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    Set (CSP Rel ℕ) :=
  {F | F.WellFormed arity ∧
    ∃ σ : ℕ → D, F.eval sem σ = true ∧
      ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v}

namespace UCSP

/-- Membership characterization for `UCSP`. -/
theorem mem_iff {Rel D : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} :
    F ∈ UCSP arity sem ↔ F.WellFormed arity ∧
      ∃ σ : ℕ → D, F.eval sem σ = true ∧
        ∀ τ : ℕ → D, F.eval sem τ = true → ∀ v ∈ F.vars, τ v = σ v :=
  Iff.rfl

/-! ### One-hot CNF compilation for finite-domain CSP instances -/

/-- Exact-one clauses forcing variable `v` to select a unique value `a ∈ Fin d` via Boolean
variables `d * v + a`. -/
private def oneHotVarClauses (d v : ℕ) : CNF ℕ :=
  ((List.range d).map fun a => (d * v + a, true)) ::
    (List.range d).flatMap fun a =>
      ((List.range d).filter fun b => decide (a < b)).map fun b =>
        [(d * v + a, false), (d * v + b, false)]

/-- Compile a finite-domain CSP instance into a CNF combining exact-one variable clauses on
`F.vars` with forbidden-tuple clauses for each constraint. -/
private def oneHotCompile {Rel : Type*} (d : ℕ) (forbid : Rel → List (List ℕ))
    (F : CSP Rel ℕ) : CNF ℕ :=
  F.vars.flatMap (oneHotVarClauses d) ++
    F.flatMap fun c =>
      (forbid c.rel).map fun t =>
        (c.scope.zip t).map fun p => (d * p.1 + p.2, false)

/-- Forbidden local value tuples of relation `r` under domain enumeration `e : D ≃ Fin d`. -/
private noncomputable def forbidTable {Rel D : Type*} {d : ℕ} (e : D ≃ Fin d)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) (r : Rel) : List (List ℕ) :=
  letI := Classical.decEq (Fin (arity r) → Fin d)
  ((Finset.univ : Finset (Fin (arity r) → Fin d)).toList.filter
    fun t => !sem r (List.ofFn fun i => e.symm (t i))).map fun t =>
      List.ofFn fun i => (t i).val

private theorem mem_forbidTable_iff {Rel D : Type*} {d : ℕ} (e : D ≃ Fin d)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) {r : Rel} {t : List ℕ} :
    t ∈ forbidTable e arity sem r ↔
      ∃ tf : Fin (arity r) → Fin d,
        sem r (List.ofFn fun i => e.symm (tf i)) = false ∧
        List.ofFn (fun i => (tf i).val) = t := by
  simp [forbidTable]

/-- Canonical one-hot Boolean assignment encoding `α : ℕ → D` via `e : D ≃ Fin d`. -/
private def oneHotAssign {D : Type*} {d : ℕ} (e : D ≃ Fin d) (α : ℕ → D) (w : ℕ) : Bool :=
  decide (w % d = (e (α (w / d))).val)

private theorem oneHotAssign_at {D : Type*} {d : ℕ} (hd : 0 < d) (e : D ≃ Fin d)
    (α : ℕ → D) (v : ℕ) (a : Fin d) :
    oneHotAssign e α (d * v + a.val) = true ↔ a = e (α v) := by
  simp only [oneHotAssign, decide_eq_true_eq, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt a.isLt, Nat.mul_add_div hd, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  exact Fin.val_inj

private theorem eval_oneHotVarClauses {d : ℕ} (v : ℕ) (σ : ℕ → Bool) :
    (oneHotVarClauses d v).eval σ = true ↔ ∃! a : Fin d, σ (d * v + a.val) = true := by
  unfold oneHotVarClauses
  rw [CNF.eval_cons, Bool.and_eq_true]
  simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hatleast, hatmost⟩
    simp only [Clause.eval, List.any_map, List.any_eq_true, List.mem_range,
      Function.comp_apply, Literal.eval, beq_true] at hatleast
    obtain ⟨a, ha, hσa⟩ := hatleast
    refine ⟨⟨a, ha⟩, hσa, fun b hb => Fin.ext ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcl := hatmost _ ⟨b.val, b.isLt, a, ⟨ha, hlt⟩, rfl⟩
      simp [Clause.eval, Literal.eval, hb, hσa] at hcl
    · have hcl := hatmost _ ⟨a, ha, b.val, ⟨b.isLt, hlt⟩, rfl⟩
      simp [Clause.eval, Literal.eval, hb, hσa] at hcl
  · rintro ⟨a, ha, huniq⟩
    refine ⟨?_, ?_⟩
    · simp only [Clause.eval, List.any_map, List.any_eq_true, List.mem_range,
        Function.comp_apply, Literal.eval, beq_true]
      exact ⟨a.val, a.isLt, ha⟩
    · rintro _ ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
        Bool.or_eq_true, beq_false, Bool.not_eq_true']
      by_cases h1 : σ (d * v + i) = true
      · refine Or.inr (Bool.eq_false_iff.mpr fun h2 => ?_)
        have hEq : i = j := congrArg Fin.val ((huniq ⟨i, hi⟩ h1).trans (huniq ⟨j, hj⟩ h2).symm)
        omega
      · exact Or.inl (Bool.eq_false_iff.mpr h1)

private theorem mem_vars_oneHotCompile_iff {Rel D : Type*} {d : ℕ} (e : D ≃ Fin d)
    {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} {w : ℕ} :
    w ∈ (oneHotCompile d (forbidTable e arity sem) F).vars ↔
      ∃ v ∈ F.vars, ∃ a < d, w = d * v + a := by
  simp only [oneHotCompile, CNF.vars, List.flatten_append, List.map_append, List.mem_append,
    List.mem_map, List.mem_flatten, List.mem_flatMap]
  constructor
  · rintro (⟨l, ⟨cl, ⟨v, hv, hcl⟩, hl⟩, rfl⟩ | ⟨l, ⟨cl, ⟨c, hc, t, ht, rfl⟩, hl⟩, rfl⟩)
    · simp only [oneHotVarClauses, List.mem_cons, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range] at hcl
      rcases hcl with rfl | ⟨a, ha, b, ⟨hb, _⟩, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := by simpa only [List.mem_map, List.mem_range] using hl
        exact ⟨v, hv, a, ha, rfl⟩
      · rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hl) with rfl | rfl
        · exact ⟨v, hv, a, ha, rfl⟩
        · exact ⟨v, hv, b, hb, rfl⟩
    · obtain ⟨⟨v, a⟩, hva, rfl⟩ := List.mem_map.mp hl
      obtain ⟨tf, _, rfl⟩ := (mem_forbidTable_iff e arity sem).mp ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.of_mem_zip hva).2
      exact ⟨v, List.mem_flatMap.mpr ⟨c, hc, (List.of_mem_zip hva).1⟩, (tf i).val, (tf i).isLt, rfl⟩
  · rintro ⟨v, hv, a, ha, rfl⟩
    exact Or.inl ⟨(d * v + a, true), ⟨(List.range d).map fun x => (d * v + x, true),
      ⟨v, hv, List.mem_cons_self⟩, List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩, rfl⟩

private theorem csp_eval_of_forbidClauses {Rel D : Type*} {d : ℕ} (e : D ≃ Fin d)
    {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} (hwf : F.WellFormed arity)
    {σ : ℕ → Bool}
    (hcons : CNF.eval σ (F.flatMap fun c => (forbidTable e arity sem c.rel).map fun t =>
      (c.scope.zip t).map fun p => (d * p.1 + p.2, false)) = true)
    {α : ℕ → D} (hα : ∀ v ∈ F.vars, σ (d * v + (e (α v)).val) = true) :
    F.eval sem α = true := by
  rw [CSP.eval, List.all_eq_true]
  intro c hc
  by_contra hfalse
  have hlen := hwf c hc
  let tf : Fin (arity c.rel) → Fin d := fun i => e (α (c.scope.getD i.val 0))
  have hofFn : (List.ofFn fun i => e.symm (tf i)) = c.scope.map α := by
    simpa only [tf, Equiv.symm_apply_apply] using List.ofFn_getD_eq_map_of_length α 0 hlen
  have hmem : (List.ofFn fun i => (tf i).val) ∈ forbidTable e arity sem c.rel :=
    (mem_forbidTable_iff e arity sem).mpr ⟨tf, hofFn.symm ▸ Bool.eq_false_iff.mpr hfalse, rfl⟩
  simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map] at hcons
  have hcl := hcons _ ⟨c, hc, _, hmem, rfl⟩
  simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
    Literal.eval, beq_false, Bool.not_eq_true'] at hcl
  obtain ⟨⟨v, a⟩, hva, hfa⟩ := hcl
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hva
  rw [List.length_zip, List.length_ofFn, hlen, min_self] at hj
  rw [List.getElem_zip, List.getElem_ofFn] at hj_eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj_eq
  have hj' : j < c.scope.length := by omega
  have hv : c.scope[j]'hj' ∈ F.vars := List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hj'⟩
  have hget : c.scope.getD j 0 = c.scope[j]'hj' := by simp [List.getElem?_eq_getElem hj']
  simp only [tf, hget] at hfa
  exact Bool.false_ne_true (hfa.symm.trans (hα _ hv))

private theorem forbidClauses_of_csp_eval {Rel D : Type*} {d : ℕ} (e : D ≃ Fin d)
    {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} (hwf : F.WellFormed arity)
    {σ : ℕ → Bool} (hoh : ∀ v ∈ F.vars, ∃! a : Fin d, σ (d * v + a.val) = true)
    {α : ℕ → D} (hα : ∀ v ∈ F.vars, σ (d * v + (e (α v)).val) = true)
    (hF : F.eval sem α = true) :
    CNF.eval σ (F.flatMap fun c => (forbidTable e arity sem c.rel).map fun t =>
      (c.scope.zip t).map fun p => (d * p.1 + p.2, false)) = true := by
  simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_map,
    forall_exists_index, and_imp]
  rintro _ c hc t ht rfl
  obtain ⟨tf, htf, rfl⟩ := (mem_forbidTable_iff e arity sem).mp ht
  have hlen := hwf c hc
  have hceval : sem c.rel (c.scope.map α) = true := (List.all_eq_true.mp hF) c hc
  have hex : ∃ i : Fin (arity c.rel), tf i ≠ e (α (c.scope[i.val]'(by omega))) := by
    by_contra hall
    push Not at hall
    have heq : (List.ofFn fun i => e.symm (tf i)) = c.scope.map α :=
      List.ext_getElem (by simp [hlen]) fun j hj _ => by
        simp [hall ⟨j, by simpa using hj⟩]
    rw [heq] at htf
    exact Bool.false_ne_true (htf.symm.trans hceval)
  obtain ⟨i, hi⟩ := hex
  have hi' : i.val < c.scope.length := by omega
  simp only [Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
    Literal.eval, beq_false, Bool.not_eq_true']
  refine ⟨(c.scope[i.val], (tf i).val),
    List.mem_iff_getElem.mpr ⟨i.val, by simp [hi', i.isLt], by simp⟩,
    Bool.eq_false_iff.mpr fun htrue => hi ?_⟩
  exact (hoh _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi'⟩)).unique htrue
    (hα _ (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi'⟩))

private theorem eval_oneHotCompile_iff {Rel D : Type*} [Nonempty D] {d : ℕ} (e : D ≃ Fin d)
    {arity : Rel → ℕ} {sem : Rel → List D → Bool} {F : CSP Rel ℕ} (hwf : F.WellFormed arity)
    (σ : ℕ → Bool) :
    (oneHotCompile d (forbidTable e arity sem) F).eval σ = true ↔
      (∀ v ∈ F.vars, ∃! a : Fin d, σ (d * v + a.val) = true) ∧
      (∃ α : ℕ → D, (∀ v ∈ F.vars, σ (d * v + (e (α v)).val) = true) ∧
        F.eval sem α = true) := by
  classical
  rw [oneHotCompile, CNF.eval_append, Bool.and_eq_true]
  have h1 : CNF.eval σ (F.vars.flatMap (oneHotVarClauses d)) = true ↔
      ∀ v ∈ F.vars, ∃! a : Fin d, σ (d * v + a.val) = true := by
    simp only [CNF.eval, List.all_flatMap, List.all_eq_true]
    exact forall₂_congr fun v _ => by
      simpa only [CNF.eval, List.all_eq_true] using eval_oneHotVarClauses (d := d) v σ
  rw [h1]
  constructor
  · rintro ⟨hoh, hcons⟩
    let α : ℕ → D := fun v =>
      if hv : v ∈ F.vars then e.symm (Classical.choose (hoh v hv)) else Classical.arbitrary D
    have hα : ∀ v ∈ F.vars, σ (d * v + (e (α v)).val) = true := fun v hv => by
      simpa only [α, hv, ↓reduceDIte, Equiv.apply_symm_apply] using
        (Classical.choose_spec (hoh v hv)).1
    exact ⟨hoh, α, hα, csp_eval_of_forbidClauses e hwf hcons hα⟩
  · rintro ⟨hoh, α, hα, hF⟩
    exact ⟨hoh, forbidClauses_of_csp_eval e hwf hoh hα hF⟩

private theorem eval_oneHotCompile_oneHotAssign {Rel D : Type*} [Nonempty D] {d : ℕ}
    (hd : 0 < d) (e : D ≃ Fin d) {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {F : CSP Rel ℕ} (hwf : F.WellFormed arity) {α : ℕ → D} (hα : F.eval sem α = true) :
    (oneHotCompile d (forbidTable e arity sem) F).eval (oneHotAssign e α) = true :=
  (eval_oneHotCompile_iff e hwf _).mpr
    ⟨fun v _ => ⟨e (α v), (oneHotAssign_at hd e α v _).mpr rfl,
      fun a ha => (oneHotAssign_at hd e α v a).mp ha⟩,
     α, fun v _ => (oneHotAssign_at hd e α v _).mpr rfl, hα⟩

/-! ### Polynomial-time computability of the one-hot compiler -/

private theorem computableInPolyTime_oneHotLit {α : Type} {encA : α ↪ List Bool}
    (d : ℕ) (b : Bool) {fv fa : α → ℕ}
    (hv : ComputableInPolyTime fv encA encNat) (ha : ComputableInPolyTime fa encA encUnary) :
    ComputableInPolyTime (fun x => (d * fv x + fa x, b)) encA (encProd encNat encBool) := by
  have hab : ComputableInPolyTime fa encA encNat := ComputableInPolyTime.unary_to_binary.comp ha
  polytime

private theorem computableInPolyTime_oneHotVarClauses (d : ℕ) :
    ComputableInPolyTime (oneHotVarClauses d) encNat encCNF := by
  let encLit := encProd encNat encBool
  have hfirst : ComputableInPolyTime (fun v : ℕ => (List.range d).map fun a => (d * v + a, true))
      encNat (encList encLit) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime)
      (computableInPolyTime_oneHotLit d true (by polytime) (by polytime))
  have hrest : ComputableInPolyTime
      (fun v : ℕ => (List.range d).flatMap fun a =>
        ((List.range d).filter fun b => decide (a < b)).map fun b =>
          [(d * v + a, false), (d * v + b, false)])
      encNat encCNF := by
    let encP := encProd encNat encUnary
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by polytime) ?_
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range d).filter fun b => decide (p.2 < b))
        encP (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (encA := encUnary) (by polytime) (by polytime)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hl1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (d * p.1.1 + p.1.2, false))
        (encProd encP encUnary) encLit :=
      computableInPolyTime_oneHotLit d false (by polytime) (by polytime)
    have hl2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (d * p.1.1 + p.2, false))
        (encProd encP encUnary) encLit :=
      computableInPolyTime_oneHotLit d false (by polytime) (by polytime)
    polytime
  polytime [oneHotVarClauses, encCNF]

private theorem computableInPolyTime_oneHotCompile {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (d : ℕ) (forbid : Rel → List (List ℕ)) :
    ComputableInPolyTime (oneHotCompile d forbid) (encCSP encRel encNat) encCNF := by
  let encF := encCSP encRel encNat
  let encC := encConstraint encRel encNat
  have hpart1 : ComputableInPolyTime (fun F : CSP Rel ℕ => F.vars.flatMap (oneHotVarClauses d))
      encF encCNF :=
    ComputableInPolyTime.flatMapWithInput (CSP.computableInPolyTime_vars encRel encNat)
      ((computableInPolyTime_oneHotVarClauses d).comp (by polytime))
  have hpart2 : ComputableInPolyTime
      (fun F : CSP Rel ℕ => F.flatMap fun c =>
        (forbid c.rel).map fun t => (c.scope.zip t).map fun p => (d * p.1 + p.2, false))
      encF encCNF := by
    have ht : ComputableInPolyTime forbid encRel (encList (encList encUnary)) := by polytime
    refine ComputableInPolyTime.flatMapWithInput (by polytime) ?_
    let encP := encProd encF encC
    have hft : ComputableInPolyTime (fun p : CSP Rel ℕ × Constraint Rel ℕ => forbid p.2.rel)
        encP (encList (encList encUnary)) :=
      ht.comp (encConstraint_rel_polyTime (by polytime))
    refine ComputableInPolyTime.mapWithInput hft ?_
    let encQ := encProd encP (encList encUnary)
    have hscope := encConstraint_scope_polyTime
      (by polytime : ComputableInPolyTime
        (fun q : (CSP Rel ℕ × Constraint Rel ℕ) × List ℕ => q.1.2) encQ encC)
    have hzip : ComputableInPolyTime
        (fun q : (CSP Rel ℕ × Constraint Rel ℕ) × List ℕ => q.1.2.scope.zip q.2)
        encQ (encList (encProd encNat encUnary)) := by
      polytime
    refine ComputableInPolyTime.mapWithInput hzip ?_
    exact computableInPolyTime_oneHotLit d false (by polytime) (by polytime)
  polytime [oneHotCompile, encCNF]

/-! ### Complexity upper bounds for `UCSP` -/

private theorem mem_iff_oneHotCompile_mem_USAT {Rel D : Type*} [Nonempty D] {d : ℕ}
    (hd : 0 < d) (e : D ≃ Fin d) {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {F : CSP Rel ℕ} (hwf : F.WellFormed arity) :
    F ∈ UCSP arity sem ↔ oneHotCompile d (forbidTable e arity sem) F ∈ USAT := by
  simp only [mem_iff, hwf, true_and, mem_USAT]
  constructor
  · rintro ⟨α, hα, hα_uniq⟩
    refine ⟨oneHotAssign e α, eval_oneHotCompile_oneHotAssign hd e hwf hα, fun σ hσ w hw => ?_⟩
    obtain ⟨hoh, β, hβ, hFβ⟩ := (eval_oneHotCompile_iff e hwf σ).mp hσ
    have hβ_eq : ∀ v ∈ F.vars, β v = α v := hα_uniq β hFβ
    obtain ⟨v, hv, a, ha, rfl⟩ := (mem_vars_oneHotCompile_iff e).mp hw
    rw [Bool.eq_iff_iff, oneHotAssign_at hd e α v ⟨a, ha⟩, ← hβ_eq v hv]
    refine ⟨fun ht => (hoh v hv).unique (y₁ := ⟨a, ha⟩) ht (hβ v hv), fun heq => ?_⟩
    rw [show a = (e (β v)).val from congrArg Fin.val heq]
    exact hβ v hv
  · rintro ⟨σ, hσ, hσ_uniq⟩
    obtain ⟨hoh, α, hα, hFα⟩ := (eval_oneHotCompile_iff e hwf σ).mp hσ
    refine ⟨α, hFα, fun β hβ v hv => ?_⟩
    have hmem : d * v + (e (β v)).val ∈ (oneHotCompile d (forbidTable e arity sem) F).vars :=
      (mem_vars_oneHotCompile_iff e).mpr ⟨v, hv, (e (β v)).val, (e (β v)).isLt, rfl⟩
    have hbit := hσ_uniq (oneHotAssign e β) (eval_oneHotCompile_oneHotAssign hd e hwf hβ) _ hmem
    have htrue : σ (d * v + (e (β v)).val) = true :=
      hbit.symm.trans ((oneHotAssign_at hd e β v (e (β v))).mpr rfl)
    exact e.injective ((hoh v hv).unique htrue (hα v hv))

/-- For any fixed finite relation alphabet `Rel` and finite domain `D`, `UCSP arity sem` reduces
in polynomial time to `USAT` under the framed binary-variable CSP encoding. -/
theorem polyTimeReducible_USAT {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    PolyTimeReducible (encCSP encRel encNat) encCNF (UCSP arity sem) USAT := by
  rcases isEmpty_or_nonempty D with hEmpty | hNe
  · refine ⟨fun _ => [[]], by polytime, fun F => ?_⟩
    have hno : F ∉ UCSP arity sem := fun h => by
      obtain ⟨_, σ, _⟩ := mem_iff.mp h
      exact hEmpty.false (σ 0)
    have hunsat : ([[]] : CNF ℕ) ∉ USAT := fun ⟨_, h, _⟩ => by simp [CNF.eval, Clause.eval] at h
    exact iff_of_false hno hunsat
  · let _ : Fintype D := Fintype.ofFinite D
    let d : ℕ := Fintype.card D
    let e : D ≃ Fin d := Fintype.equivFin D
    let reduce : CSP Rel ℕ → CNF ℕ := fun F =>
      if F.validArity arity then oneHotCompile d (forbidTable e arity sem) F else [[]]
    refine ⟨reduce, (CSP.computableInPolyTime_validArity encRel arity).ite
      (computableInPolyTime_oneHotCompile encRel d (forbidTable e arity sem))
      (by polytime), fun F => ?_⟩
    dsimp only [reduce]
    split_ifs with hvalid
    · exact mem_iff_oneHotCompile_mem_USAT Fintype.card_pos e
        ((CSP.validArity_eq_true_iff arity F).mp hvalid)
    · have hnw := mt (CSP.validArity_eq_true_iff arity F).mpr hvalid
      exact iff_of_false (fun h => hnw (mem_iff.mp h).1)
        (fun ⟨_, h, _⟩ => by simp [CNF.eval, Clause.eval] at h)

/-- Every fixed finite-domain constraint language has `UCSP arity sem ∈ US`. -/
theorem mem_US {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    UCSP arity sem ∈ US (encCSP encRel encNat) :=
  (polyTimeReducible_USAT encRel arity sem).mem_US USAT_usComplete.1

/-- Every fixed finite-domain constraint language has `UCSP arity sem ∈ DP`. -/
theorem mem_DP {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    UCSP arity sem ∈ DP (encCSP encRel encNat) :=
  US_subset_DP (mem_US encRel arity sem)

/-- When a constant `d₀ : D` satisfies every relation in the fixed finite-domain language,
non-membership in `UCSP arity sem` reduces in polynomial time to `SAT`: on well-formed instances,
`fun _ => d₀` is always satisfying, so `F ∉ UCSP arity sem` iff some satisfying assignment differs
from `d₀` on at least one occurring variable. -/
theorem polyTimeReducible_compl_SAT_of_const {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (d₀ : D) (hconst : ∀ r, sem r (List.replicate (arity r) d₀) = true) :
    PolyTimeReducible (encCSP encRel encNat) encCNF (UCSP arity sem)ᶜ SAT := by
  have : Nonempty D := ⟨d₀⟩
  let _ : Fintype D := Fintype.ofFinite D
  let d : ℕ := Fintype.card D
  have hd : 0 < d := Fintype.card_pos
  let e : D ≃ Fin d := Fintype.equivFin D
  let forbid := forbidTable e arity sem
  let diffClause : CSP Rel ℕ → Clause ℕ := fun F => F.vars.map fun v => (d * v + (e d₀).val, false)
  let reduce : CSP Rel ℕ → CNF ℕ := fun F =>
    if F.validArity arity then diffClause F :: oneHotCompile d forbid F else []
  have hcl : ComputableInPolyTime diffClause
      (encCSP encRel encNat) (encList (encProd encNat encBool)) :=
    ComputableInPolyTime.mapWithInput (CSP.computableInPolyTime_vars encRel encNat)
      (computableInPolyTime_oneHotLit d false (by polytime) (by polytime))
  have hcomp := computableInPolyTime_oneHotCompile encRel d forbid
  have hpoly : ComputableInPolyTime reduce (encCSP encRel encNat) encCNF :=
    (CSP.computableInPolyTime_validArity encRel arity).ite (by polytime [encCNF]) (by polytime)
  refine ⟨reduce, hpoly, fun F => ?_⟩
  dsimp only [reduce]
  split_ifs with hvalid
  · have hwf := (CSP.validArity_eq_true_iff arity F).mp hvalid
    have hconst_sat : F.eval sem (fun _ => d₀) = true :=
      List.all_eq_true.mpr fun c hc => by
        simp [Constraint.eval, List.map_const', hwf c hc, hconst c.rel]
    simp only [Set.mem_compl_iff, mem_iff, hwf, true_and, mem_SAT, CNF.Satisfiable,
      CNF.eval_cons, Bool.and_eq_true]
    constructor
    · intro hnot
      have hex : ∃ τ : ℕ → D, F.eval sem τ = true ∧ ∃ v ∈ F.vars, τ v ≠ d₀ := by
        by_contra hall
        push Not at hall
        exact hnot ⟨fun _ => d₀, hconst_sat, hall⟩
      obtain ⟨τ, hτ, v₀, hv₀, hne⟩ := hex
      refine ⟨oneHotAssign e τ, ?_, eval_oneHotCompile_oneHotAssign hd e hwf hτ⟩
      simp only [diffClause, Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
        Literal.eval, beq_false, Bool.not_eq_true']
      exact ⟨v₀, hv₀, Bool.eq_false_iff.mpr fun ht =>
        hne (e.injective ((oneHotAssign_at hd e τ v₀ (e d₀)).mp ht).symm)⟩
    · rintro ⟨σ, hdiff, hcomp⟩ ⟨σ₀, _, huniq⟩
      obtain ⟨_, τ, hτ, hFτ⟩ := (eval_oneHotCompile_iff e hwf σ).mp hcomp
      simp only [diffClause, Clause.eval, List.any_map, List.any_eq_true, Function.comp_apply,
        Literal.eval, beq_false, Bool.not_eq_true'] at hdiff
      obtain ⟨v, hv, hfv⟩ := hdiff
      have heq : τ v = d₀ := (huniq τ hFτ v hv).trans (huniq (fun _ => d₀) hconst_sat v hv).symm
      exact Bool.false_ne_true (hfv.symm.trans (heq ▸ hτ v hv))
  · have hnw := mt (CSP.validArity_eq_true_iff arity F).mpr hvalid
    exact iff_of_true (fun h => hnw (mem_iff.mp h).1) ⟨fun _ => false, rfl⟩

/-- If a fixed finite-domain constraint language is preserved by a constant `d₀ : D`, then
`UCSP arity sem ∈ coNP`. -/
theorem mem_coNP_of_const {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (d₀ : D) (hconst : ∀ r, sem r (List.replicate (arity r) d₀) = true) :
    UCSP arity sem ∈ coNP (encCSP encRel encNat) :=
  PolyTimeReducible.mem_NP (polyTimeReducible_compl_SAT_of_const encRel arity sem d₀ hconst)
    SAT.mem_NP

end UCSP

end Cslib.Complexity
