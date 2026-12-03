/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.EqualityContraction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.Gadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Polymorphism
import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Replacement
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.OrderOfElement

/-!
# Polymorphism Reductions and Constant Expansion for Finite-Domain CSPs

This module establishes two foundational polynomial-time many-one reductions for finite-domain
exact-arity CSPs (`Cslib.Complexity.ExactCSPSAT`) in native `Cslib.Complexity.PolyTimeReducible`,
combining `FiniteDomain.InvPol`, `FiniteDomain.EqualityContraction`, and shared gadget replacement
(`CSP.replaceGadgets`):

## Source mapping

1. **Polymorphism inclusion reductions (`polyTimeReducible_of_polymorphisms`,
   `polyTimeReducible_of_polymorphisms_all_arities`):**
   Formalize [Chen2006CSP], Theorem 3.15 and Proposition 3.9 (arXiv v1, pp. 8 and 11), and
   [Bodirsky2026], Corollary 22.6 (Section 21.2) and Lemma 17.2 (Section 15.3), arXiv v3 HTML:
   * **Domain and alphabets:** `[Finite D]`, `[Finite Src]`, and `[Nonempty Rel]`. When `D` is
     empty both decision problems are `∅` and the constant map `fun _ ↦ []` reduces them directly.
     `[Nonempty Rel]` supplies a fixed malformed target instance `CSP.malformedReject` for the
     exact-arity guard `ExactCSPSAT.polyTimeReducible_of_guard` (when `Rel` is empty and `D` is
     nonempty, `CSP Rel ℕ` contains only the satisfiable empty conjunction `[]`, so no reject
     target exists).
   * **Empty source relations:** `polyTimeReducible_of_polymorphisms` assumes positive-arity
     polymorphism inclusion (`0 < k`) and `hne : ∀ r : Src, (CSP.relation ... r).Nonempty`,
     matching `PPDefEq` without `⊥`. `polyTimeReducible_of_polymorphisms_all_arities` drops `hne`
     by also assuming inclusion of nullary (`k = 0`) polymorphisms, which forces the target
     language to lack any constant tuple satisfying all relations and yields a fixed well-formed
     unsatisfiable target instance.
   * **Resource model:** proves native multi-tape Turing machine `PolyTimeReducible` under
     `encCSP encSrc encNat` → `encCSP encRel encNat` (framed lists/pairs, binary variable names),
     rather than the linear-time bound of [Bodirsky2026], Corollary 22.6 and Lemma 17.2 or
     logspace remark of [Chen2006CSP], p. 8.

2. **Constant expansion of finite cores (`polyTimeReducible_core_with_constants`):**
   Formalizes the non-trivial reduction direction `CSP(Γ, ({d})_{d ∈ D}) ≤_p CSP(Γ)` of
   [Bodirsky2026], Section 17.1, Corollary 17.5 (via Lemma 17.3 and Proposition 17.4, arXiv v3
   HTML):
   * **Hypotheses:** `[Finite D]`, `[DecidableEq D]`, `[Finite Rel]`, `[Nonempty Rel]` (for the
     exact-arity reject target), and `IsCore arity sem`.
   * **Construction:** defines the automorphism orbit of a fixed enumeration `Fin |D| ≃ D` by a
     `PPDefEq` gadget (Proposition 17.4), identifies every constant-constrained variable with the
     corresponding anchor port via `eqRepTable` (Lemma 17.3), and recovers a satisfying assignment
     using the inverse automorphism (a positive iterate of the bijective endomorphism on finite
     `D`).

## Main definitions

* `Cslib.Complexity.FinCSP.arityWithConsts`, `Cslib.Complexity.FinCSP.semWithConsts`: constant
  expansion of a finite-domain constraint language by all unary singletons `{(d)}`.

## Main results

* `Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms`: positive-arity polymorphism
  inclusion implies native polynomial-time reduction for nonempty source relations.
* `Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms_all_arities`: all-arities
  polymorphism reduction allowing empty source relations.
* `Cslib.Complexity.FinCSP.polyTimeReducible_core_with_constants`: native polynomial-time reduction
  from the constant expansion of a finite core to the core itself.
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private theorem getD_idxOf_of_mem {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    l.getD (l.idxOf v) 0 = v := by
  have hlt := List.idxOf_lt_length_iff.mpr hv
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

private theorem polyTimeReducible_of_not_nonempty {D : Type*} (hD : ¬ Nonempty D)
    {Src Rel : Type} (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List D → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT D srcArity srcSem) (ExactCSPSAT D arity sem) := by
  refine ⟨fun _ ↦ [], .const [], fun F ↦ ?_⟩
  simp only [ExactCSPSAT.mem_iff]
  exact ⟨fun ⟨_, σ, _⟩ ↦ (hD ⟨σ 0⟩).elim, fun ⟨_, σ, _⟩ ↦ (hD ⟨σ 0⟩).elim⟩

/-- Any well-formed instance containing a constraint whose relation is empty is unsatisfiable. -/
private theorem not_satisfiable_of_empty_rel {D Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List D → Bool} {F : CSP Rel ℕ} (hwf : F.WellFormed arity)
    {c : Constraint Rel ℕ} (hc : c ∈ F) (hemp : ¬ (CSP.relation arity sem c.rel).Nonempty) :
    ¬ F.Satisfiable sem := by
  rintro ⟨σ, hσ⟩
  have hlen := hwf c hc
  have hev := (List.all_eq_true.mp hσ) c hc
  refine hemp ⟨fun i : Fin (arity c.rel) ↦ σ (c.scope.getD i.val 0), ?_⟩
  rw [CSP.mem_relation_iff, List.ofFn_getD_eq_map_of_length σ 0 hlen]
  exact hev

/-- On a finite domain `D`, the inverse of a bijective unary polymorphism is a positive iterate of
it, hence also a unary polymorphism of the same constraint language. -/
private theorem hasPolymorphism_symm_of_bijective {D Rel : Type*} [Finite D]
    {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {π : D → D} (hπPol : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ π (x 0)))
    (hπBij : Function.Bijective π) :
    CSP.HasPolymorphism arity sem
      (fun x : Fin 1 → D ↦ (Equiv.ofBijective π hπBij).symm (x 0)) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let eπ : Equiv.Perm D := Equiv.ofBijective π hπBij
  let k := orderOf eπ
  have hk : 0 < k := orderOf_pos eπ
  have hpow : eπ ^ k = 1 := pow_orderOf_eq_one eπ
  have hsymmEq : ∀ d : D, eπ.symm d = π^[k - 1] d := by
    intro d
    have h1 : (eπ ^ k) (eπ.symm d) = eπ.symm d := by simp [hpow]
    have h2 : (eπ ^ k) (eπ.symm d) = (eπ ^ (k - 1)) d := by
      have hkEq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hkEq, pow_succ]
      simp [Equiv.Perm.mul_apply]
    have h3 : ∀ t : ℕ, ∀ x : D, (eπ ^ t) x = π^[t] x := by
      intro t
      induction t with
      | zero => intro x; rfl
      | succ t iht =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', iht]
        rfl
    rw [← h1, h2, h3]
  have hiterPol : ∀ t : ℕ, CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ π^[t] (x 0)) := by
    intro t
    induction t with
    | zero => exact fun _ ↦ isPolymorphism_projection (0 : Fin 1) _
    | succ t iht =>
      intro r
      have hcomp := (hπPol r).comp (fun _ ↦ iht r)
      simpa [Function.iterate_succ_apply'] using hcomp
  intro r a ha
  simpa [eπ, hsymmEq] using hiterPol (k - 1) r a ha

/-! ### Polymorphism reductions -/

/-- **Polymorphism reduction (positive arities, nonempty source relations):**
For constraint languages `Γ` (finite, nonempty relations) and `Δ` (nonempty alphabet) over a
finite domain `D`, if every positive-arity (`0 < k`) polymorphism of `Δ` preserves `Γ`, then
`ExactCSPSAT D srcArity srcSem` is native polynomial-time many-one reducible to
`ExactCSPSAT D arity sem`.

Formalizes [Chen2006CSP], Theorem 3.15 and Proposition 3.9 (arXiv v1, pp. 8 and 11), and
[Bodirsky2026], Corollary 22.6 (Section 21.2) and Lemma 17.2 (Section 15.3), arXiv v3 HTML, in
native `PolyTimeReducible` with explicit exact-arity rejection (`[Nonempty Rel]`). -/
theorem polyTimeReducible_of_polymorphisms {D : Type*} [Finite D]
    {Src Rel : Type} [Finite Src] [Nonempty Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List D → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hne : ∀ r : Src, (CSP.relation srcArity srcSem r).Nonempty)
    (hpol : ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → D) → D,
      CSP.HasPolymorphism arity sem f → CSP.HasPolymorphism srcArity srcSem f) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT D srcArity srcSem) (ExactCSPSAT D arity sem) := by
  classical
  by_cases hD : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    let _ : Fintype Src := Fintype.ofFinite Src
    have hg : ∀ r : Src, Nonempty (PPDefEq arity sem (CSP.relation srcArity srcSem r)) := fun r ↦
      exists_ppDefEq_of_polymorphisms arity sem _ (hne r)
        fun k hk f hf ↦ hpol k hk f hf r
    let gadgets : ∀ r : Src, PPDefEq arity sem (CSP.relation srcArity srcSem r) :=
      fun r ↦ Classical.choice (hg r)
    let B : ℕ := Finset.univ.sup fun r : Src ↦ (gadgets r).numAux
    have hB : ∀ r : Src, (gadgets r).numAux ≤ B :=
      fun r ↦ Finset.le_sup (f := fun r : Src ↦ (gadgets r).numAux) (Finset.mem_univ r)
    let templates : Src → CSP Rel (Bool × ℕ) := fun r ↦
      (gadgets r).body.relabel (Sum.elim (fun i ↦ (false, i.val)) (fun j ↦ (true, j.val)))
    let eqPairNats : Src → List (ℕ × ℕ) := fun r ↦
      (gadgets r).eqPairs.map fun p ↦ (p.1.val, p.2.val)
    let extractEdges : CSP Src ℕ → List (ℕ × ℕ) := fun F ↦
      let vs := F.distinctVars
      F.flatMap fun c ↦
        (eqPairNats c.rel).map fun p ↦
          (vs.idxOf (c.scope.getD p.1 0), vs.idxOf (c.scope.getD p.2 0))
    let contract : CSP Src ℕ → CSP Src ℕ := fun F ↦
      let vs := F.distinctVars
      let rep := eqRepTable vs.length (extractEdges F)
      F.relabel fun v ↦ rep.getD (vs.idxOf v) 0
    let compile : CSP Src ℕ → CSP Rel ℕ := fun F ↦
      CSP.replaceGadgets B templates (contract F)
    let r₀ : Rel := Classical.arbitrary Rel
    let reject : CSP Rel ℕ := CSP.malformedReject arity r₀
    have hreject : reject ∉ ExactCSPSAT D arity sem :=
      fun h ↦ CSP.not_wellFormed_malformedReject arity r₀ h.1
    have heqF : ComputableInPolyTime eqPairNats encSrc (encList (encProd encUnary encUnary)) :=
      ComputableInPolyTime.of_finite eqPairNats
    have hedges_poly : ComputableInPolyTime extractEdges
        (encCSP encSrc encNat) (encList (encProd encUnary encUnary)) := by
      dsimp only [extractEdges]
      fun_prop
    have hrep_poly : ComputableInPolyTime
        (fun F : CSP Src ℕ ↦ eqRepTable F.distinctVars.length (extractEdges F))
        (encCSP encSrc encNat) (encList encUnary) :=
      computableInPolyTime_eqRepTable (by fun_prop) hedges_poly
    have hcontract_poly : ComputableInPolyTime contract
        (encCSP encSrc encNat) (encCSP encSrc encNat) := by
      dsimp only [contract]
      unfold CSP.relabel Constraint.relabel
      refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' ?_
      refine encConstraint_mk_polyTime (by fun_prop) ?_
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.listGetDWithInput (hrep_poly.comp (by fun_prop)) (by fun_prop) 0)
    have hcompile_poly : ComputableInPolyTime compile
        (encCSP encSrc encNat) (encCSP encRel encNat) :=
      (CSP.computableInPolyTime_replaceGadgets encSrc encRel B templates).comp hcontract_poly
    refine ExactCSPSAT.polyTimeReducible_of_guard encSrc srcArity srcSem reject
      hcompile_poly (fun F hwf ↦ ?_) hreject
    have hwfTpl : ∀ r : Src, (templates r).WellFormed arity := by
      intro r c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      simpa [Constraint.relabel] using (gadgets r).wellFormed d hd
    have hwfComp : (compile F).WellFormed arity :=
      CSP.wellFormed_replaceGadgets B templates hwfTpl (contract F)
    rw [ExactCSPSAT.mem_iff, and_iff_right hwfComp,
      CSP.satisfiable_replaceGadgets_exists_iff (fun r ↦ (gadgets r).numAux)
        (fun r ↦ (gadgets r).body) B hB (contract F)]
    let vs := F.distinctVars
    let m := vs.length
    let edges := extractEdges F
    let rep := eqRepTable m edges
    have hscopeMem {c : Constraint Src ℕ} (hcF : c ∈ F) (j : Fin (srcArity c.rel)) :
        c.scope.getD j.val 0 ∈ vs := by
      rw [List.getD_eq_getElem _ _ ((hwf c hcF).symm ▸ j.isLt)]
      exact CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem _⟩)
    have hrelScope {c : Constraint Src ℕ} (hcF : c ∈ F) (j : Fin (srcArity c.rel)) :
        (c.scope.map fun v ↦ rep.getD (vs.idxOf v) 0).getD j.val 0 =
          rep.getD (vs.idxOf (c.scope.getD j.val 0)) 0 := by
      have hj : j.val < c.scope.length := (hwf c hcF).symm ▸ j.isLt
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    constructor
    · rintro ⟨σ, hσ⟩
      have hσEdge : ∀ u w : ℕ, EdgeAdj m edges u w → σ (vs.getD u 0) = σ (vs.getD w 0) := by
        have hpair : ∀ a b : ℕ, (a, b) ∈ edges → σ (vs.getD a 0) = σ (vs.getD b 0) := by
          intro a b hmem
          obtain ⟨c, hcF, hp⟩ := List.mem_flatMap.mp hmem
          obtain ⟨p, hpMem, hpeq⟩ := List.mem_map.mp hp
          obtain ⟨q, hqMem, rfl⟩ := List.mem_map.mp hpMem
          have hca : vs.idxOf (c.scope.getD q.1.val 0) = a := congrArg Prod.fst hpeq
          have hcb : vs.idxOf (c.scope.getD q.2.val 0) = b := congrArg Prod.snd hpeq
          have hsatC : (fun j : Fin (srcArity c.rel) ↦ σ (c.scope.getD j.val 0)) ∈
              CSP.relation srcArity srcSem c.rel := by
            rw [CSP.mem_relation_iff, List.ofFn_getD_eq_map_of_length σ 0 (hwf c hcF)]
            exact (List.all_eq_true.mp hσ) c hcF
          rw [← hca, getD_idxOf_of_mem (hscopeMem hcF q.1),
            ← hcb, getD_idxOf_of_mem (hscopeMem hcF q.2)]
          exact ((gadgets c.rel).correct _).mp hsatC |>.1 q hqMem
        intro u w ⟨_, _, hadj⟩
        rcases hadj with h | h
        · exact hpair u w h
        · exact (hpair w u h).symm
      refine ⟨fun u ↦ σ (vs.getD u 0), fun c' hc' ↦ ?_⟩
      obtain ⟨c, hcF, rfl⟩ := List.mem_map.mp hc'
      have hsatC : (fun j : Fin (srcArity c.rel) ↦ σ (c.scope.getD j.val 0)) ∈
          CSP.relation srcArity srcSem c.rel := by
        rw [CSP.mem_relation_iff, List.ofFn_getD_eq_map_of_length σ 0 (hwf c hcF)]
        exact (List.all_eq_true.mp hσ) c hcF
      obtain ⟨b, hb⟩ := ((gadgets c.rel).correct _).mp hsatC |>.2
      refine ⟨b, ?_⟩
      have hfree (j : Fin (srcArity c.rel)) :
          σ (vs.getD ((c.scope.map fun v ↦ rep.getD (vs.idxOf v) 0).getD j.val 0) 0) =
            σ (c.scope.getD j.val 0) := by
        rw [hrelScope hcF j]
        have hvMem := hscopeMem hcF j
        have hu : vs.idxOf (c.scope.getD j.val 0) < m := List.idxOf_lt_length_iff.mpr hvMem
        have hsame := edgeAdj_eqvGen_congr (fun k ↦ σ (vs.getD k 0)) hσEdge
          (eqRepTable_getD_eqvGen m edges hu)
        rw [← hsame, getD_idxOf_of_mem hvMem]
      simpa only [Constraint.relabel, vs, m, edges, rep, hfree] using hb
    · rintro ⟨σ', hσ'⟩
      let σ : ℕ → D := fun v ↦ σ' (rep.getD (vs.idxOf v) 0)
      refine ⟨σ, ?_⟩
      rw [CSP.eval, List.all_eq_true]
      intro c hcF
      obtain ⟨b, hb⟩ := hσ' (c.relabel fun v ↦ rep.getD (vs.idxOf v) 0)
        (List.mem_map.mpr ⟨c, hcF, rfl⟩)
      have hsat : (fun j : Fin (srcArity c.rel) ↦ σ (c.scope.getD j.val 0)) ∈
          CSP.relation srcArity srcSem c.rel := by
        rw [(gadgets c.rel).correct]
        refine ⟨fun p hp ↦ ?_, b, ?_⟩
        · have hu : vs.idxOf (c.scope.getD p.1.val 0) < m :=
            List.idxOf_lt_length_iff.mpr (hscopeMem hcF p.1)
          have hw : vs.idxOf (c.scope.getD p.2.val 0) < m :=
            List.idxOf_lt_length_iff.mpr (hscopeMem hcF p.2)
          have heMem : (vs.idxOf (c.scope.getD p.1.val 0),
              vs.idxOf (c.scope.getD p.2.val 0)) ∈ edges :=
            List.mem_flatMap.mpr ⟨c, hcF, List.mem_map.mpr
              ⟨(p.1.val, p.2.val), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩⟩
          have heqRep := (eqRepTable_getD_eq_iff m edges hu hw).mpr
            (Relation.EqvGen.rel _ _ ⟨hu, hw, Or.inl heMem⟩)
          dsimp only [σ]
          rw [heqRep]
        · simpa only [Constraint.relabel, hrelScope hcF, σ] using hb
      have hsat' := CSP.mem_relation_iff.mp hsat
      rwa [List.ofFn_getD_eq_map_of_length σ 0 (hwf c hcF)] at hsat'
  · exact polyTimeReducible_of_not_nonempty hD encSrc encRel srcArity srcSem arity sem

/-- **All-arities polymorphism reduction (allowing empty source relations):**
When polymorphism inclusion `Pol(Δ) ⊆ Pol(Γ)` also includes nullary (`k = 0`) operations, empty
relations in `Γ` are permitted without extra nonemptiness assumptions: if `Γ` contains an empty
relation, nullary inclusion implies no constant tuple satisfies every relation of `Δ`, yielding a
fixed well-formed unsatisfiable target instance.

Extends `polyTimeReducible_of_polymorphisms` ([Chen2006CSP], Theorem 3.15, arXiv v1, p. 11;
[Bodirsky2026], Corollary 22.6, arXiv v3 HTML, Section 21.2) to handle empty source relations
without introducing a falsity constant `⊥`. -/
theorem polyTimeReducible_of_polymorphisms_all_arities {D : Type*} [Finite D]
    {Src Rel : Type} [Finite Src] [Nonempty Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    (srcArity : Src → ℕ) (srcSem : Src → List D → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hpol : ∀ (k : ℕ) (f : (Fin k → D) → D),
      CSP.HasPolymorphism arity sem f → CSP.HasPolymorphism srcArity srcSem f) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT D srcArity srcSem) (ExactCSPSAT D arity sem) := by
  classical
  by_cases hD : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    by_cases hne : ∀ r : Src, (CSP.relation srcArity srcSem r).Nonempty
    · exact polyTimeReducible_of_polymorphisms encSrc encRel srcArity srcSem arity sem hne
        fun k _ f hf ↦ hpol k f hf
    · push Not at hne
      obtain ⟨rEmpty, hrEmpty⟩ := hne
      have hnoConst : ∀ d : D,
          ∃ r : Rel, (fun _ : Fin (arity r) ↦ d) ∉ CSP.relation arity sem r := by
        intro d
        by_contra hAll
        push Not at hAll
        have hconstΔ : CSP.HasPolymorphism arity sem (fun _ : Fin 0 → D ↦ d) :=
          fun r _ _ ↦ hAll r
        have hconstΓ := hpol 0 (fun _ : Fin 0 → D ↦ d) hconstΔ rEmpty
        have hmem : (fun _ : Fin (srcArity rEmpty) ↦ d) ∈ CSP.relation srcArity srcSem rEmpty :=
          hconstΓ (fun j ↦ j.elim0) (fun j ↦ j.elim0)
        exact Set.notMem_empty _ (hrEmpty ▸ hmem)
      choose witRel hwitRel using hnoConst
      let unsatInst : CSP Rel ℕ :=
        (Finset.univ : Finset D).toList.map fun d ↦
          ⟨witRel d, List.replicate (arity (witRel d)) 0⟩
      have hunsat : ¬ unsatInst.Satisfiable sem := by
        rintro ⟨σ, hσ⟩
        have hc : (⟨witRel (σ 0), List.replicate (arity (witRel (σ 0))) 0⟩ : Constraint Rel ℕ) ∈
            unsatInst := List.mem_map.mpr ⟨σ 0, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
        have hev := (List.all_eq_true.mp hσ) _ hc
        have hlist : (List.replicate (arity (witRel (σ 0))) 0).map σ =
            List.ofFn (fun _ : Fin (arity (witRel (σ 0))) ↦ σ 0) := by
          simp [List.map_replicate, List.ofFn_const]
        rw [Constraint.eval, hlist] at hev
        exact hwitRel (σ 0) (CSP.mem_relation_iff.mpr hev)
      let nonEmptySrc : Type := {r : Src // (CSP.relation srcArity srcSem r).Nonempty}
      let _ : Finite nonEmptySrc := Subtype.finite
      let encNE : nonEmptySrc ↪ List Bool := ⟨fun r ↦ encSrc r.val, fun _ _ h ↦
        Subtype.ext (encSrc.injective h)⟩
      have hredNE := polyTimeReducible_of_polymorphisms encNE encRel
        (fun r : nonEmptySrc ↦ srcArity r.val) (fun r : nonEmptySrc ↦ srcSem r.val)
        arity sem (fun r ↦ r.property) fun k _ f hf r ↦ hpol k f hf r.val
      obtain ⟨fNE, hfNE_poly, hfNE_corr⟩ := hredNE
      let hasEmpty : CSP Src ℕ → Bool :=
        fun F ↦ F.any fun c ↦ decide (¬ (CSP.relation srcArity srcSem c.rel).Nonempty)
      have hhasEmpty_poly : ComputableInPolyTime hasEmpty (encCSP encSrc encNat) encBool := by
        have hrelEmpty : ComputableInPolyTime
            (fun r : Src ↦ decide (¬ (CSP.relation srcArity srcSem r).Nonempty)) encSrc encBool :=
          ComputableInPolyTime.of_finite _
        exact ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
          (hrelEmpty.comp (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)))
      let r₀ : Rel := Classical.arbitrary Rel
      let reject : CSP Rel ℕ := CSP.malformedReject arity r₀
      have hreject : reject ∉ ExactCSPSAT D arity sem :=
        fun h ↦ CSP.not_wellFormed_malformedReject arity r₀ h.1
      by_cases hneSub : Nonempty nonEmptySrc
      · let dNE : nonEmptySrc := Classical.choice hneSub
        let toNE : Src → nonEmptySrc := fun r ↦
          if h : (CSP.relation srcArity srcSem r).Nonempty then ⟨r, h⟩ else dNE
        let liftCSP : CSP Src ℕ → CSP nonEmptySrc ℕ := fun F ↦
          F.map fun c ↦ ⟨toNE c.rel, c.scope⟩
        have htoNE_poly : ComputableInPolyTime toNE encSrc encNE :=
          ComputableInPolyTime.of_finite toNE
        have hlift_poly : ComputableInPolyTime liftCSP
            (encCSP encSrc encNat) (encCSP encNE encNat) := by
          dsimp only [liftCSP]
          fun_prop
        let reduce : CSP Src ℕ → CSP Rel ℕ := fun F ↦
          if hasEmpty F then unsatInst else fNE (liftCSP F)
        have hred_poly : ComputableInPolyTime reduce
            (encCSP encSrc encNat) (encCSP encRel encNat) :=
          hhasEmpty_poly.ite' (.const unsatInst) (hfNE_poly.comp hlift_poly)
        refine ExactCSPSAT.polyTimeReducible_of_guard encSrc srcArity srcSem reject
          hred_poly (fun F hwf ↦ ?_) hreject
        dsimp only [reduce]
        split_ifs with hemp
        · simp only [hasEmpty, List.any_eq_true, decide_eq_true_eq] at hemp
          obtain ⟨c, hcF, hcEmpty⟩ := hemp
          have hnotSat := not_satisfiable_of_empty_rel hwf hcF hcEmpty
          exact ⟨fun h ↦ absurd h hnotSat, fun h ↦ absurd h.2 hunsat⟩
        · have hallNE : ∀ c ∈ F, (CSP.relation srcArity srcSem c.rel).Nonempty := by
            intro c hc
            by_contra hnot
            exact hemp (List.any_eq_true.mpr ⟨c, hc, decide_eq_true hnot⟩)
          rw [← hfNE_corr (liftCSP F)]
          have hwfLift : (liftCSP F).WellFormed (fun r : nonEmptySrc ↦ srcArity r.val) := by
            intro c hc
            obtain ⟨d, hdF, rfl⟩ := List.mem_map.mp hc
            simpa [toNE, hallNE d hdF] using hwf d hdF
          rw [ExactCSPSAT.mem_iff, and_iff_right hwfLift]
          have hevalEq : ∀ σ : ℕ → D,
              (liftCSP F).eval (fun r : nonEmptySrc ↦ srcSem r.val) σ = F.eval srcSem σ := by
            intro σ
            simp only [liftCSP, CSP.eval, List.all_map]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [List.all_eq_true, Function.comp_apply]
            refine forall₂_congr fun c hc ↦ ?_
            simp [Constraint.eval, toNE, hallNE c hc]
          simp only [CSP.Satisfiable, hevalEq]
      · let reduce : CSP Src ℕ → CSP Rel ℕ := fun F ↦
          if F.isEmpty then [] else unsatInst
        have hred_poly : ComputableInPolyTime reduce
            (encCSP encSrc encNat) (encCSP encRel encNat) :=
          (ComputableInPolyTime.listIsEmpty' _).ite' (.const []) (.const unsatInst)
        refine ExactCSPSAT.polyTimeReducible_of_guard encSrc srcArity srcSem reject
          hred_poly (fun F hwf ↦ ?_) hreject
        cases F with
        | nil =>
          simp [reduce, ExactCSPSAT.mem_iff, CSP.WellFormed, CSP.Satisfiable, CSP.eval]
        | cons c tl =>
          have hcEmpty : ¬ (CSP.relation srcArity srcSem c.rel).Nonempty :=
            fun h ↦ hneSub ⟨⟨c.rel, h⟩⟩
          have hnotSat := not_satisfiable_of_empty_rel hwf (List.mem_cons_self ..) hcEmpty
          simp only [reduce, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h ↦ absurd h hnotSat, fun h ↦ absurd h.2 hunsat⟩
  · exact polyTimeReducible_of_not_nonempty hD encSrc encRel srcArity srcSem arity sem

/-! ### Constant expansion of finite cores -/

/-- Arities for the constant-expanded language `Rel ⊕ D` adding all unary singletons `{(d)}`. -/
@[expose] def arityWithConsts {D Rel : Type*} (arity : Rel → ℕ) : Rel ⊕ D → ℕ
  | Sum.inl r => arity r
  | Sum.inr _ => 1

/-- Semantics for the constant-expanded language `Rel ⊕ D` adding all unary singletons `{(d)}`. -/
@[expose] def semWithConsts {D Rel : Type*} [DecidableEq D] (sem : Rel → List D → Bool) :
    Rel ⊕ D → List D → Bool
  | Sum.inl r, l => sem r l
  | Sum.inr d, [x] => decide (x = d)
  | Sum.inr _, _ => false

private def coreConstEdges {Rel D : Type} (m : ℕ) (gadEqPairs : List (ℕ × ℕ)) (dIdx : D → ℕ)
    (F : CSP (Rel ⊕ D) ℕ) : List (ℕ × ℕ) :=
  let vs := F.distinctVars
  gadEqPairs ++ F.flatMap fun c ↦
    match c.rel with
    | Sum.inl _ => []
    | Sum.inr d => [(m + vs.idxOf (c.scope.getD 0 0), dIdx d)]

private def coreConstCompile {Rel D : Type} (m : ℕ) (gadEqPairs : List (ℕ × ℕ))
    (gadBody : CSP Rel (Bool × ℕ)) (dIdx : D → ℕ) (F : CSP (Rel ⊕ D) ℕ) : CSP Rel ℕ :=
  let vs := F.distinctVars
  let tot := m + vs.length
  let rep := eqRepTable tot (coreConstEdges m gadEqPairs dIdx F)
  let anchorCSP : CSP Rel ℕ :=
    gadBody.relabel fun p ↦ if p.1 then 2 * p.2 + 1 else 2 * rep.getD p.2 0
  let bodyCSP : CSP Rel ℕ :=
    F.flatMap fun c ↦
      match c.rel with
      | Sum.inl r =>
        [⟨r, c.scope.map fun v ↦ 2 * rep.getD (m + vs.idxOf v) 0⟩]
      | Sum.inr _ => []
  anchorCSP ++ bodyCSP

private theorem computableInPolyTime_coreConstEdges {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (m : ℕ) (gadEqPairs : List (ℕ × ℕ)) (dIdx : D → ℕ) :
    ComputableInPolyTime (coreConstEdges (Rel := Rel) m gadEqPairs dIdx)
      (encCSP (encSum encRel encD) encNat) (encList (encProd encUnary encUnary)) := by
  have hIsRight : ComputableInPolyTime (Sum.isRight (α := Rel) (β := D))
      (encSum encRel encD) encBool := ComputableInPolyTime.of_finite _
  have hdIdx : ComputableInPolyTime (Sum.elim (fun _ : Rel ↦ 0) dIdx)
      (encSum encRel encD) encUnary := ComputableInPolyTime.of_finite _
  have hconstEdges : ComputableInPolyTime
      (fun F : CSP (Rel ⊕ D) ℕ ↦ F.flatMap fun c ↦
        match c.rel with
        | Sum.inl _ => []
        | Sum.inr d => [(m + F.distinctVars.idxOf (c.scope.getD 0 0), dIdx d)])
      (encCSP (encSum encRel encD) encNat) (encList (encProd encUnary encUnary)) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' ?_
    have hfun : (fun q : CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ ↦
        match q.2.rel with
        | Sum.inl _ => ([] : List (ℕ × ℕ))
        | Sum.inr d => [(m + q.1.distinctVars.idxOf (q.2.scope.getD 0 0), dIdx d)]) =
        (fun q ↦ if q.2.rel.isRight then
          [(m + q.1.distinctVars.idxOf (q.2.scope.getD 0 0),
            Sum.elim (fun _ ↦ 0) dIdx q.2.rel)] else []) := by
      funext q; cases q.2.rel <;> rfl
    rw [hfun]
    fun_prop
  exact ComputableInPolyTime.listAppend' (.const gadEqPairs) hconstEdges

private theorem computableInPolyTime_coreConstCompile {Rel D : Type} [Finite Rel] [Finite D]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (m : ℕ) (gadEqPairs : List (ℕ × ℕ)) (gadBody : CSP Rel (Bool × ℕ))
    (dIdx : D → ℕ) (r₀ : Rel) :
    ComputableInPolyTime (coreConstCompile m gadEqPairs gadBody dIdx)
      (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat) := by
  have hedges_poly := computableInPolyTime_coreConstEdges encRel encD m gadEqPairs dIdx
  have hrep_poly : ComputableInPolyTime
      (fun F : CSP (Rel ⊕ D) ℕ ↦
        eqRepTable (m + F.distinctVars.length) (coreConstEdges m gadEqPairs dIdx F))
      (encCSP (encSum encRel encD) encNat) (encList encUnary) :=
    computableInPolyTime_eqRepTable (by fun_prop) hedges_poly
  have hanchor : ComputableInPolyTime
      (fun F : CSP (Rel ⊕ D) ℕ ↦
        gadBody.relabel fun p ↦ if p.1 then 2 * p.2 + 1
          else 2 * (eqRepTable (m + F.distinctVars.length)
            (coreConstEdges m gadEqPairs dIdx F)).getD p.2 0)
      (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat) := by
    refine ComputableInPolyTime.mapConst gadBody fun c _ ↦ ?_
    refine encConstraint_mk_polyTime (.const c.rel) ?_
    refine ComputableInPolyTime.mapConst c.scope fun p _ ↦ ?_
    by_cases hp : p.1
    · simpa [hp] using ComputableInPolyTime.const (encIn := encCSP (encSum encRel encD) encNat)
        (encOut := encNat) (2 * p.2 + 1)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      fun_prop
  have hbody : ComputableInPolyTime
      (fun F : CSP (Rel ⊕ D) ℕ ↦
        F.flatMap fun c ↦
          match c.rel with
          | Sum.inl r => [⟨r, c.scope.map fun v ↦
              2 * (eqRepTable (m + F.distinctVars.length)
                (coreConstEdges m gadEqPairs dIdx F)).getD
                (m + F.distinctVars.idxOf v) 0⟩]
          | Sum.inr _ => [])
      (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat) := by
    have hIsLeft : ComputableInPolyTime (Sum.isLeft (α := Rel) (β := D))
        (encSum encRel encD) encBool := ComputableInPolyTime.of_finite _
    have hgetR : ComputableInPolyTime (Sum.elim (id : Rel → Rel) (fun _ : D ↦ r₀))
        (encSum encRel encD) encRel := ComputableInPolyTime.of_finite _
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' ?_
    have hfun : (fun q : CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ ↦
        match q.2.rel with
        | Sum.inl r => [⟨r, q.2.scope.map fun v ↦
            2 * (eqRepTable (m + q.1.distinctVars.length)
              (coreConstEdges m gadEqPairs dIdx q.1)).getD
              (m + q.1.distinctVars.idxOf v) 0⟩]
        | Sum.inr _ => ([] : CSP Rel ℕ)) =
        (fun q ↦ if q.2.rel.isLeft then
          [⟨Sum.elim id (fun _ ↦ r₀) q.2.rel,
            q.2.scope.map fun v ↦
              2 * (eqRepTable (m + q.1.distinctVars.length)
                (coreConstEdges m gadEqPairs dIdx q.1)).getD
                (m + q.1.distinctVars.idxOf v) 0⟩] else []) := by
      funext q; cases q.2.rel <;> rfl
    rw [hfun]
    have hnewsc : ComputableInPolyTime
        (fun q : CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ ↦
          q.2.scope.map fun v ↦
            2 * (eqRepTable (m + q.1.distinctVars.length)
              (coreConstEdges m gadEqPairs dIdx q.1)).getD
              (m + q.1.distinctVars.idxOf v) 0)
        (encProd (encCSP (encSum encRel encD) encNat)
          (encConstraint (encSum encRel encD) encNat)) (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      have hrv := ComputableInPolyTime.listGetDWithInput
        (encIn := encProd (encProd (encCSP (encSum encRel encD) encNat)
          (encConstraint (encSum encRel encD) encNat)) encNat)
        (hrep_poly.comp
          (g := fun z : (CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ) × ℕ ↦ z.1.1) (by fun_prop))
        (show ComputableInPolyTime
            (fun z : (CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ) × ℕ ↦
              m + z.1.1.distinctVars.idxOf z.2)
            _ encUnary by fun_prop) 0
      exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hsingle : ComputableInPolyTime
        (fun q : CSP (Rel ⊕ D) ℕ × Constraint (Rel ⊕ D) ℕ ↦
          [⟨Sum.elim id (fun _ ↦ r₀) q.2.rel,
            q.2.scope.map fun v ↦
              2 * (eqRepTable (m + q.1.distinctVars.length)
                (coreConstEdges m gadEqPairs dIdx q.1)).getD
                (m + q.1.distinctVars.idxOf v) 0⟩])
        (encProd (encCSP (encSum encRel encD) encNat)
          (encConstraint (encSum encRel encD) encNat)) (encCSP encRel encNat) :=
      (encConstraint_mk_polyTime (by fun_prop) hnewsc).cons' (.const [])
    exact (hIsLeft.comp (encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _))).ite'
      hsingle (.const [])
  exact (ComputableInPolyTime.listAppend (encConstraint encRel encNat)).comp (hanchor.prod hbody)

/-- **Constant expansion of a finite core (`CSP(Γ, ({d})_{d ∈ D}) ≤_p CSP(Γ)`):**
Expanding a finite core constraint language over a finite domain `D` by all unary constant
singleton relations `{(d)}` yields an exact-arity CSP native polynomial-time reducible to the
original core CSP under `encCSP (encSum encRel encD) encNat` → `encCSP encRel encNat`.

Formalizes the non-trivial reduction direction of [Bodirsky2026], Section 17.1, Corollary 17.5
(via Lemma 17.3 and Proposition 17.4, arXiv v3 HTML), with `[Nonempty Rel]` supplying the fixed
malformed reject target for `ExactCSPSAT.polyTimeReducible_of_guard`. -/
theorem polyTimeReducible_core_with_constants {D : Type} [Finite D] [DecidableEq D]
    {Rel : Type} [Finite Rel] [Nonempty Rel]
    (encRel : Rel ↪ List Bool) (encD : D ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hcore : IsCore arity sem) :
    PolyTimeReducible (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat)
      (ExactCSPSAT D (arityWithConsts arity) (semWithConsts sem))
      (ExactCSPSAT D arity sem) := by
  classical
  by_cases hD : Nonempty D
  · let _ : Fintype D := Fintype.ofFinite D
    let m : ℕ := Fintype.card D
    obtain ⟨eD⟩ : Nonempty (Fin m ≃ D) := ⟨(Fintype.equivFin D).symm⟩
    let IsAuto : (D → D) → Prop := fun π ↦
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ π (x 0)) ∧ Function.Bijective π
    let Raut : Set (Fin m → D) := {a | ∃ π : D → D, IsAuto π ∧ ∀ i : Fin m, a i = π (eD i)}
    have hRautNE : Raut.Nonempty := ⟨eD, id,
      ⟨fun _ ↦ isPolymorphism_projection (0 : Fin 1) _, Function.bijective_id⟩, fun _ ↦ rfl⟩
    have hRautInv : ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → D) → D,
        CSP.HasPolymorphism arity sem f → IsPolymorphism f Raut := by
      intro k _ f hf mat hmat
      choose πs hπAuto hπEq using hmat
      let h : D → D := fun d ↦ f (fun j ↦ πs j d)
      have hhPol : CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ h (x 0)) := fun r ↦
        (hf r).comp fun j ↦ (hπAuto j).1 r
      refine ⟨h, ⟨hhPol, hcore h hhPol⟩, fun i ↦ ?_⟩
      simp only [h]
      congr 1
      funext j
      exact hπEq j i
    obtain ⟨gad⟩ := exists_ppDefEq_of_polymorphisms arity sem Raut hRautNE hRautInv
    let gadBody : CSP Rel (Bool × ℕ) :=
      gad.body.relabel (Sum.elim (fun i ↦ (false, i.val)) (fun j ↦ (true, j.val)))
    let gadEqPairs : List (ℕ × ℕ) := gad.eqPairs.map fun p ↦ (p.1.val, p.2.val)
    let dIdx : D → ℕ := fun d ↦ (eD.symm d).val
    let extractEdges : CSP (Rel ⊕ D) ℕ → List (ℕ × ℕ) := coreConstEdges m gadEqPairs dIdx
    let compile : CSP (Rel ⊕ D) ℕ → CSP Rel ℕ := coreConstCompile m gadEqPairs gadBody dIdx
    obtain ⟨r₀⟩ := ‹Nonempty Rel›
    let reject : CSP Rel ℕ := CSP.malformedReject arity r₀
    have hreject : reject ∉ ExactCSPSAT D arity sem :=
      fun h ↦ CSP.not_wellFormed_malformedReject arity r₀ h.1
    have hcompile_poly : ComputableInPolyTime compile
        (encCSP (encSum encRel encD) encNat) (encCSP encRel encNat) :=
      computableInPolyTime_coreConstCompile encRel encD m gadEqPairs gadBody dIdx r₀
    refine ExactCSPSAT.polyTimeReducible_of_guard (encSum encRel encD)
      (arityWithConsts arity) (semWithConsts sem) reject hcompile_poly (fun F hwf ↦ ?_) hreject
    have hwfComp : (compile F).WellFormed arity := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        simpa [Constraint.relabel] using gad.wellFormed e he
      · obtain ⟨d, hd, hcMem⟩ := List.mem_flatMap.mp h2
        cases hrel : d.rel with
        | inl r =>
          simp only [hrel, List.mem_singleton] at hcMem
          subst hcMem
          simpa [arityWithConsts, hrel] using hwf d hd
        | inr _ => simp [hrel] at hcMem
    rw [ExactCSPSAT.mem_iff, and_iff_right hwfComp]
    let vs := F.distinctVars
    let tot := m + vs.length
    let edges := extractEdges F
    let rep := eqRepTable tot edges
    constructor
    · rintro ⟨σ, hσ⟩
      let d₀ : D := Classical.arbitrary D
      let valAt : ℕ → D := fun k ↦ if hk : k < m then eD ⟨k, hk⟩ else σ (vs.getD (k - m) 0)
      have hvalEdge : ∀ u w : ℕ, EdgeAdj tot edges u w → valAt u = valAt w := by
        have hpair : ∀ a b : ℕ, (a, b) ∈ edges → valAt a = valAt b := by
          intro a b hab
          rcases List.mem_append.mp hab with h1 | h2
          · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h1
            have ha' : a = p.1.val := (congrArg Prod.fst hpeq).symm
            have hb' : b = p.2.val := (congrArg Prod.snd hpeq).symm
            have hgadEq := (gad.correct eD).mp ⟨id,
              ⟨fun _ ↦ isPolymorphism_projection (0 : Fin 1) _, Function.bijective_id⟩,
              fun _ ↦ rfl⟩ |>.1 p hp
            simp only [valAt, ha', hb', p.1.isLt, p.2.isLt, ↓reduceDIte]
            exact hgadEq
          · obtain ⟨c, hcF, hcmem⟩ := List.mem_flatMap.mp h2
            cases hrel : c.rel with
            | inl _ => simp [hrel] at hcmem
            | inr d =>
              simp only [hrel, List.mem_singleton] at hcmem
              have ha' : a = m + vs.idxOf (c.scope.getD 0 0) := congrArg Prod.fst hcmem
              have hb' : b = (eD.symm d).val := congrArg Prod.snd hcmem
              have hlen1 : c.scope.length = 1 := by
                simpa [arityWithConsts, hrel] using hwf c hcF
              rcases c with ⟨crel, cscope⟩
              dsimp at hrel hlen1 ha'
              rcases cscope with _ | ⟨v, _ | ⟨_, _⟩⟩
              · simp at hlen1
              · have hev := (List.all_eq_true.mp hσ) ⟨crel, [v]⟩ hcF
                simp only [Constraint.eval, hrel, semWithConsts, List.map_cons, List.map_nil,
                  decide_eq_true_eq] at hev
                have hvMem : v ∈ vs :=
                  CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨⟨crel, [v]⟩, hcF, by simp⟩)
                simp only [List.getD_cons_zero] at ha'
                simp only [valAt, ha', hb', (eD.symm d).isLt, ↓reduceDIte,
                  show ¬ m + vs.idxOf v < m by omega, Nat.add_sub_cancel_left,
                  getD_idxOf_of_mem hvMem, Fin.eta, Equiv.apply_symm_apply]
                exact hev
              · simp at hlen1
        intro u w ⟨_, _, h⟩
        rcases h with h1 | h2
        · exact hpair u w h1
        · exact (hpair w u h2).symm
      obtain ⟨bAux, hbAux⟩ := ((gad.correct eD).mp ⟨id,
        ⟨fun _ ↦ isPolymorphism_projection (0 : Fin 1) _, Function.bijective_id⟩,
        fun _ ↦ rfl⟩).2
      let τ : ℕ → D := fun x ↦
        if x % 2 = 0 then valAt (x / 2)
        else if hj : (x / 2) < gad.numAux then bAux ⟨x / 2, hj⟩ else d₀
      refine ⟨τ, ?_⟩
      simp only [compile, coreConstCompile, CSP.eval, List.all_append, Bool.and_eq_true]
      constructor
      · change (gadBody.relabel fun p ↦
            if p.1 then 2 * p.2 + 1 else 2 * rep.getD p.2 0).eval sem τ = true
        dsimp only [gadBody]
        rw [CSP.eval_relabel, CSP.eval_relabel]
        have harg : ((τ ∘ fun p : Bool × ℕ ↦ if p.1 then 2 * p.2 + 1 else 2 * rep.getD p.2 0) ∘
            Sum.elim (fun i : Fin m ↦ (false, i.val)) (fun j : Fin gad.numAux ↦ (true, j.val))) =
            Sum.elim eD bAux := by
          funext x
          cases x with
          | inl i =>
            have hi : i.val < tot := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
            have hsame := edgeAdj_eqvGen_congr valAt hvalEdge
              (eqRepTable_getD_eqvGen tot edges hi)
            simp only [Function.comp_apply, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, τ,
              Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
            rw [← hsame]
            simp [valAt, i.isLt]
          | inr j =>
            have hhalf : (2 * j.val + 1) / 2 = j.val := by omega
            simp [Function.comp_apply, τ, hhalf, j.isLt]
        rw [harg]
        exact hbAux
      · rw [List.all_flatMap, List.all_eq_true]
        intro c hcF
        cases hrel : c.rel with
        | inr _ => simp
        | inl r =>
          simp only [List.all_cons, List.all_nil, Bool.and_true, Constraint.eval, List.map_map]
          have hmap :
              c.scope.map (τ ∘ fun v ↦ 2 * rep.getD (m + vs.idxOf v) 0) = c.scope.map σ := by
            refine List.map_congr_left fun v hv ↦ ?_
            have hvMem : v ∈ vs :=
              CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c, hcF, hv⟩)
            have hu : m + vs.idxOf v < tot :=
              Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr hvMem) m
            have hsame := edgeAdj_eqvGen_congr valAt hvalEdge
              (eqRepTable_getD_eqvGen tot edges hu)
            simp only [Function.comp_apply, τ, Nat.mul_mod_right, ↓reduceIte,
              Nat.mul_div_right _ (by omega : 0 < 2)]
            rw [← hsame]
            simp only [valAt, show ¬ m + vs.idxOf v < m by omega, ↓reduceDIte,
              Nat.add_sub_cancel_left, getD_idxOf_of_mem hvMem]
          rw [hmap]
          have hev := (List.all_eq_true.mp hσ) c hcF
          simpa [Constraint.eval, semWithConsts, hrel] using hev
    · rintro ⟨τ, hτ⟩
      simp only [compile, coreConstCompile, CSP.eval, List.all_append, Bool.and_eq_true] at hτ
      obtain ⟨hanc, hbod⟩ := hτ
      let aAnc : Fin m → D := fun i ↦ τ (2 * rep.getD i.val 0)
      have haAncMem : aAnc ∈ Raut := by
        rw [gad.correct]
        refine ⟨fun p hp ↦ ?_, fun j ↦ τ (2 * j.val + 1), ?_⟩
        · have h1 : p.1.val < tot := Nat.lt_of_lt_of_le p.1.isLt (Nat.le_add_right _ _)
          have h2 : p.2.val < tot := Nat.lt_of_lt_of_le p.2.isLt (Nat.le_add_right _ _)
          have heMem : (p.1.val, p.2.val) ∈ edges :=
            List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hrepEq := (eqRepTable_getD_eq_iff tot edges h1 h2).mpr
            (Relation.EqvGen.rel _ _ ⟨h1, h2, Or.inl heMem⟩)
          dsimp only [aAnc, rep]
          rw [hrepEq]
        · change (gadBody.relabel fun p ↦
              if p.1 then 2 * p.2 + 1 else 2 * rep.getD p.2 0).eval sem τ = true at hanc
          dsimp only [gadBody] at hanc
          rw [CSP.eval_relabel, CSP.eval_relabel] at hanc
          have harg : ((τ ∘ fun p : Bool × ℕ ↦ if p.1 then 2 * p.2 + 1 else 2 * rep.getD p.2 0) ∘
              Sum.elim (fun i : Fin m ↦ (false, i.val))
                (fun j : Fin gad.numAux ↦ (true, j.val))) =
              Sum.elim aAnc (fun j ↦ τ (2 * j.val + 1)) := by
            funext x; cases x <;> rfl
          rwa [harg] at hanc
      obtain ⟨π, ⟨hπPol, hπBij⟩, hπEq⟩ := haAncMem
      let eπ : D ≃ D := Equiv.ofBijective π hπBij
      have hinvPol := hasPolymorphism_symm_of_bijective hπPol hπBij
      let σ : ℕ → D := fun v ↦ eπ.symm (τ (2 * rep.getD (m + vs.idxOf v) 0))
      refine ⟨σ, ?_⟩
      rw [CSP.eval, List.all_eq_true]
      intro c hcF
      cases hrel : c.rel with
      | inl r =>
        rw [List.all_flatMap, List.all_eq_true] at hbod
        have hcb := hbod c hcF
        simp only [hrel, List.all_cons, List.all_nil, Bool.and_true, Constraint.eval] at hcb
        have hlen : c.scope.length = arity r := by
          simpa [arityWithConsts, hrel] using hwf c hcF
        have hGev := hinvPol.eval [⟨r, c.scope⟩]
          (by intro d hd; simpa [List.mem_singleton.mp hd] using hlen)
          (fun _ : Fin 1 ↦ fun v ↦ τ (2 * rep.getD (m + vs.idxOf v) 0))
          (fun _ ↦ by
            simpa [CSP.eval, Constraint.eval, List.map_map, Function.comp_def] using hcb)
        simpa [CSP.eval, Constraint.eval, semWithConsts, hrel, σ] using hGev
      | inr d =>
        have hlen1 : c.scope.length = 1 := by
          simpa [arityWithConsts, hrel] using hwf c hcF
        rcases c with ⟨crel, cscope⟩
        dsimp at hrel hlen1
        rcases cscope with _ | ⟨v, _ | ⟨_, _⟩⟩
        · simp at hlen1
        · have hvMem : v ∈ vs :=
            CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨⟨crel, [v]⟩, hcF, by simp⟩)
          have hu : m + vs.idxOf v < tot :=
            Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr hvMem) m
          have hw : (eD.symm d).val < tot :=
            Nat.lt_of_lt_of_le (eD.symm d).isLt (Nat.le_add_right _ _)
          have heMem : (m + vs.idxOf v, (eD.symm d).val) ∈ edges :=
            List.mem_append_right _
              (List.mem_flatMap.mpr ⟨⟨crel, [v]⟩, hcF, by simp [hrel, vs, dIdx]⟩)
          have hrepEq := (eqRepTable_getD_eq_iff tot edges hu hw).mpr
            (Relation.EqvGen.rel _ _ ⟨hu, hw, Or.inl heMem⟩)
          have hτEq : τ (2 * rep.getD (m + vs.idxOf v) 0) = π d := by
            rw [hrepEq]
            simpa [aAnc] using hπEq (eD.symm d)
          simp only [Constraint.eval, hrel, semWithConsts, List.map_cons, List.map_nil,
            decide_eq_true_eq, σ, hτEq]
          exact eπ.symm_apply_apply d
        · simp at hlen1
  · exact polyTimeReducible_of_not_nonempty hD (encSum encRel encD) encRel
      (arityWithConsts arity) (semWithConsts sem) arity sem

end Cslib.Complexity.FinCSP
