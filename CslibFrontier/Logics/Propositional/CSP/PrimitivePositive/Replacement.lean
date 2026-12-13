/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive
public import CslibFrontier.Logics.Propositional.CSP.Boolean
import Mathlib.Data.List.Enum
import Mathlib.Data.List.GetD

/-!
# Pure fixed-gadget replacement

The existing primitive-positive gadget is instantiated in the original source scope, with
free names `2*v` and private auxiliary names `2*(B*i+j)+1`. The exact-arity guard and semantic
correctness retain repeated variables, duplicate constraints, empty and nullary instances.

This module contains the unchanged logical replacement declarations formerly in the native
runtime module. It has no native computability imports or runtime certificates. The native
module publicly imports this topic, preserving the original declaration names and visibility.

## Main definitions

* `Cslib.Logic.PL.CSP.PPGadget.template`: uniform local free and auxiliary ports.
* `Cslib.Logic.PL.CSP.instantiate`: instantiate one fixed template at a source scope.
* `Cslib.Logic.PL.CSP.replaceGadgets`: exact flat-mapped replacement body.
* `Cslib.Logic.PL.CSP.replaceGadgetsGuarded`: exact-arity guarded replacement.

## Main results

* `Cslib.Logic.PL.CSP.satisfiable_replaceGadgets_exists_iff`: domain-general replacement semantics
  over arbitrary nonempty domains.
* `Cslib.Logic.PL.CSP.satisfiable_replaceGadgets_iff`: semantics on well-formed Boolean source
  bodies.
* `Cslib.Logic.PL.CSP.wellFormed_satisfiable_replaceGadgetsGuarded_iff`: all-raw guarded semantics.

The construction is the equality-free case of [Chen2006CSP], Proposition 3.9, arXiv v1, p. 8.
-/

public section

namespace Cslib.Logic.PL.CSP

variable {Src Rel : Type} {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {srcArity : Src → ℕ} {srcSem : Src → List Bool → Bool}

namespace PPGadget

/-- Uniform local ports: `false` denotes a free port and `true` an auxiliary port.
The natural indices are bounded constants, encoded in unary. -/
@[expose] def template {n : ℕ} {R : Set (Fin n → Bool)} (g : PPGadget arity sem R) :
    CSP Rel (Bool × ℕ) :=
  g.body.relabel (Sum.elim (fun i => (false, i.val)) (fun i => (true, i.val)))

end PPGadget

/-- Instantiate a local template at one source scope and constraint index. -/
@[expose] def instantiate (B index : ℕ) (scope : List ℕ) (body : CSP Rel (Bool × ℕ)) : CSP Rel ℕ :=
  body.relabel fun p => if p.1 then 2 * (B * index + p.2) + 1
    else 2 * scope.getD p.2 0

/-- Replace every source constraint, with disjoint auxiliary namespaces. -/
@[expose] def replaceGadgets (B : ℕ) (templates : Src → CSP Rel (Bool × ℕ))
    (F : CSP Src ℕ) : CSP Rel ℕ :=
  F.zipIdx.flatMap fun (⟨r, scope⟩, index) =>
    instantiate B index scope (templates r)

/-- Exact-arity guarded gadget replacement with an explicit reject instance. -/
@[expose] def replaceGadgetsGuarded (srcArity : Src → ℕ) (B : ℕ)
    (templates : Src → CSP Rel (Bool × ℕ)) (reject : CSP Rel ℕ)
    (F : CSP Src ℕ) : CSP Rel ℕ :=
  if validArity srcArity F then replaceGadgets B templates F else reject

/-- Uniform templates retain the well-formedness of the certified gadget. -/
theorem PPGadget.wellFormed_template {n : ℕ} {R : Set (Fin n → Bool)}
    (g : PPGadget arity sem R) : WellFormed arity g.template := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using g.wellFormed d hd

/-- Renaming a well-formed gadget preserves exact target arities. -/
theorem wellFormed_instantiate (B index : ℕ) (scope : List ℕ)
    (body : CSP Rel (Bool × ℕ)) (h : WellFormed arity body) :
    WellFormed arity (instantiate B index scope body) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using h d hd

/-- Replacing with well-formed templates produces well-formed target constraints. -/
theorem wellFormed_replaceGadgets (B : ℕ) (templates : Src → CSP Rel (Bool × ℕ))
    (h : ∀ r, WellFormed arity (templates r)) (F : CSP Src ℕ) :
    WellFormed arity (replaceGadgets B templates F) := by
  intro c hc
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hc
  exact wellFormed_instantiate B p.2 p.1.scope (templates p.1.rel) (h _) c hp

/-- The guarded compiler produces a well-formed result if its fixed reject instance is
well formed. -/
theorem wellFormed_replaceGadgetsGuarded (srcArity : Src → ℕ) (B : ℕ)
    (templates : Src → CSP Rel (Bool × ℕ)) (h : ∀ r, WellFormed arity (templates r))
    (reject : CSP Rel ℕ) (hr : WellFormed arity reject) (F : CSP Src ℕ) :
    WellFormed arity (replaceGadgetsGuarded srcArity B templates reject F) := by
  unfold replaceGadgetsGuarded
  split
  · exact wellFormed_replaceGadgets B templates h F
  · exact hr

/-- Instantiating an actual gadget evaluates its original body at the supplied even free
names and odd per-occurrence auxiliary names, for every fixed target assignment. No
satisfiability or arity premise is needed for this pointwise equation. -/
theorem eval_instantiate {n : ℕ} {R : Set (Fin n → Bool)}
    (g : PPGadget arity sem R) (B index : ℕ) (scope : List ℕ) (σ : ℕ → Bool) :
    (instantiate B index scope g.template).eval sem σ =
      g.body.eval sem (Sum.elim (fun i => σ (2 * scope.getD i.val 0))
        (fun j => σ (2 * (B * index + j.val) + 1))) := by
  simp only [instantiate, PPGadget.template, eval_relabel]
  congr 1 with x : 1
  cases x <;> rfl

/-- Domain-general gadget replacement semantics: replacing each source constraint `c` by a body
over `Fin (srcArity c.rel) ⊕ Fin (numAux c.rel)` with uniform auxiliary bound `B` yields a target
CSP satisfiable over any nonempty domain `D` iff some assignment to the free variables admits a
local auxiliary assignment for every constraint body. -/
theorem satisfiable_replaceGadgets_exists_iff {D : Type*} [Nonempty D]
    {sem : Rel → List D → Bool}
    (numAux : Src → ℕ) (bodies : ∀ r, CSP Rel (Fin (srcArity r) ⊕ Fin (numAux r)))
    (B : ℕ) (hB : ∀ r, numAux r ≤ B) (F : CSP Src ℕ) :
    (replaceGadgets B
        (fun r => (bodies r).relabel (Sum.elim (fun i => (false, i.val)) (fun j => (true, j.val))))
        F).Satisfiable sem ↔
      ∃ σ : ℕ → D, ∀ c ∈ F, ∃ b : Fin (numAux c.rel) → D,
        (bodies c.rel).eval sem (Sum.elim (fun j => σ (c.scope.getD j.val 0)) b) = true := by
  classical
  have hev (τ : ℕ → D) :
      (replaceGadgets B
          (fun r => (bodies r).relabel
            (Sum.elim (fun i => (false, i.val)) (fun j => (true, j.val))))
          F).eval sem τ = true ↔
      ∀ (i : ℕ) (hi : i < F.length),
        (bodies F[i].rel).eval sem
          (Sum.elim (fun j => τ (2 * F[i].scope.getD j.val 0))
            (fun j => τ (2 * (B * i + j.val) + 1))) = true := by
    rw [replaceGadgets, eval, List.all_flatMap]
    change F.zipIdx.all (fun p =>
      (instantiate B p.2 p.1.scope ((bodies p.1.rel).relabel _)).eval sem τ) = true ↔ _
    simp only [List.all_eq_true, List.forall_mem_zipIdx', instantiate, eval_relabel]
    refine forall₂_congr fun i _ => ?_
    refine Eq.congr_left ?_
    congr 1
    funext x
    cases x <;> rfl
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v => τ (2 * v), fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨fun j => τ (2 * (B * i + j.val) + 1), (hev τ).mp hτ i hi⟩
  · rintro ⟨σ, hσ⟩
    choose b hb using fun (i : ℕ) (hi : i < F.length) => hσ F[i] (List.getElem_mem hi)
    let d₀ : D := Classical.arbitrary D
    let aux : ℕ → ℕ → D := fun i j =>
      if hi : i < F.length then
        if hj : j < numAux F[i].rel then b i hi ⟨j, hj⟩ else d₀
      else d₀
    let τ : ℕ → D := fun v =>
      if v % 2 = 0 then σ (v / 2) else aux ((v / 2) / B) ((v / 2) % B)
    refine ⟨τ, (hev τ).mpr fun i hi => ?_⟩
    have hfree (v : ℕ) : τ (2 * v) = σ v := by simp [τ]
    have haux (j : Fin (numAux F[i].rel)) : τ (2 * (B * i + j.val) + 1) = b i hi j := by
      have hj : j.val < B := j.isLt.trans_le (hB _)
      have hhalf : (2 * (B * i + j.val) + 1) / 2 = B * i + j.val := by omega
      have hdiv : (B * i + j.val) / B = i := by
        rw [Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]
      simp only [τ, ite_eq_right (by omega : (2 * (B * i + j.val) + 1) % 2 ≠ 0), hhalf, hdiv,
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]
      simp [aux, hi, j.isLt]
    simpa only [hfree, haux] using hb i hi

/-- Correct gadgets preserve satisfiability on well-formed inputs.
Only a uniform bound on the number of auxiliary ports is required. -/
theorem satisfiable_replaceGadgets_iff
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (hB : ∀ r, (gadgets r).numAux ≤ B)
    (F : CSP Src ℕ) (hF : WellFormed srcArity F) :
    (replaceGadgets B (fun r => (gadgets r).template) F).Satisfiable sem ↔
      F.Satisfiable srcSem := by
  rw [show (fun r => (gadgets r).template) =
      (fun r => (gadgets r).body.relabel
        (Sum.elim (fun i => (false, i.val)) (fun j => (true, j.val)))) from rfl,
    satisfiable_replaceGadgets_exists_iff (fun r => (gadgets r).numAux)
      (fun r => (gadgets r).body) B hB F]
  refine exists_congr fun σ => ?_
  rw [eval, List.all_eq_true]
  refine forall₂_congr fun c hc => ?_
  rw [← (gadgets c.rel).correct, mem_relation_iff]
  have hlen := hF c hc
  have hscope : List.ofFn (fun j : Fin (srcArity c.rel) => σ (c.scope.getD j.val 0)) =
      c.scope.map σ := by
    refine List.ext_getElem (by simp [hlen]) fun j hj hk => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hk)]
  rw [hscope]
  rfl

/-- The exact-arity guard gives total correctness, including malformed inputs.
The supplied reject instance must be unsatisfiable. -/
theorem satisfiable_replaceGadgetsGuarded_iff
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (hB : ∀ r, (gadgets r).numAux ≤ B)
    (reject : CSP Rel ℕ) (hreject : ¬ reject.Satisfiable sem) (F : CSP Src ℕ) :
    (replaceGadgetsGuarded srcArity B (fun r => (gadgets r).template) reject F).Satisfiable sem ↔
      WellFormed srcArity F ∧ F.Satisfiable srcSem := by
  by_cases h : WellFormed srcArity F
  · simpa [replaceGadgetsGuarded, h] using satisfiable_replaceGadgets_iff gadgets B hB F h
  · simp [replaceGadgetsGuarded, h, hreject]

/-- Full guarded correctness for the exact-arity CSP decision predicate. A reject target
may fail either well-formedness or satisfiability, allowing a fixed malformed constraint. -/
theorem wellFormed_satisfiable_replaceGadgetsGuarded_iff
    (gadgets : ∀ r, PPGadget arity sem (booleanRelation srcArity srcSem r))
    (B : ℕ) (hB : ∀ r, (gadgets r).numAux ≤ B)
    (reject : CSP Rel ℕ) (hreject : ¬ (WellFormed arity reject ∧ reject.Satisfiable sem))
    (F : CSP Src ℕ) :
    (WellFormed arity (replaceGadgetsGuarded srcArity B
        (fun r => (gadgets r).template) reject F) ∧
      (replaceGadgetsGuarded srcArity B
        (fun r => (gadgets r).template) reject F).Satisfiable sem) ↔
      WellFormed srcArity F ∧ F.Satisfiable srcSem := by
  by_cases h : WellFormed srcArity F
  · have hw := wellFormed_replaceGadgets B (fun r => (gadgets r).template)
      (fun r => (gadgets r).wellFormed_template) F
    simpa [replaceGadgetsGuarded, h, hw] using satisfiable_replaceGadgets_iff gadgets B hB F h
  · simp [replaceGadgetsGuarded, h, hreject]

/-- A fixed malformed target for rejecting invalid source scopes. Any target symbol suffices. -/
@[expose] def malformedReject (arity : Rel → ℕ) (r : Rel) : CSP Rel ℕ :=
  [⟨r, List.replicate (arity r + 1) 0⟩]

/-- The fixed reject target fails exact arity independently of its semantics. -/
theorem not_wellFormed_malformedReject (arity : Rel → ℕ) (r : Rel) :
    ¬ WellFormed arity (malformedReject arity r) := by
  simp [WellFormed, malformedReject]

end Cslib.Logic.PL.CSP
