/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.CSP.ExactArity
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.WNUHardness

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver

/-!
# Bulatov–Zhuk Finite-Domain CSP Dichotomy

For every fixed finite constraint language `(arity, sem)` over a fixed finite domain `D`, its
exact-arity satisfiability problem `Cslib.Complexity.ExactCSPSAT D arity sem` lies in native `P`
when a core endomorphic image admits an idempotent weak near-unanimity (WNU) polymorphism of arity
`k ≥ 2` (`Cslib.Complexity.FinCSP.HasWNUOnCore`), and is native `NPComplete` otherwise.

This module assembles the tractability and hardness arms into a single dichotomy theorem and its
unconditional `P`-or-`NPComplete` corollary, matching the signature layout of the Boolean Schaefer
dichotomy in `CslibFrontier.Computability.Complexity.Problems.CSP.Schaefer`:

* Tractability arm (imported privately so `FourTypes.Basic` and `MultiSorted` stay out of the
  public import cone): `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_of_hasWNUOnCore`.
* Hardness arm: `Cslib.Complexity.FinCSP.npComplete_of_not_hasWNUOnCore`.

## Scope and limitations

* **Model and encoding:** `P (encCSP encRel encNat)` is native multi-tape Turing machine
  polynomial time over framed lists/pairs with binary variable indices; template-dependent
  constants (the machine and polynomial bound) are kept separate from instance size, and no
  uniform bound on template preprocessing is claimed.
* **Reductions:** `NPComplete` uses native polynomial-time many-one reductions (`PolyTimeHard`);
  the full log-space reduction endpoint of
  [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], Section 4.4 Corollary 42 (p. 18;
  log-space reduction convention in Section 3, p. 7) remains open.
* **No separation assumption:** Neither theorem assumes `P ≠ NP` (if `P = NP`, both branches
  overlap).
* **Domain and template generality:** `D : Type*` is universe-polymorphic and finite, and
  `Rel : Type` is finite (matching `ExactCSPSAT`). Repeated variables, empty scopes, nullary
  relations (`arity r = 0`), and empty relations are allowed; constraints with incorrect scope
  lengths are rejected via `CSP.WellFormed`. `ExactCSPSAT` requires a total assignment `ℕ → D`,
  so when `D` is empty `ExactCSPSAT D arity sem` is empty (including on the empty formula).
* **Source discipline:** This is an independent assembly (`original := true` in the result
  registry) using the verified background references below for algebraic CSP foundations.
  D. Zhuk, *A Proof of the CSP Dichotomy Conjecture* (J. ACM 67(5), Art. 30, 2020;
  arXiv:1704.01914v11) and A. Bulatov, *A Dichotomy Theorem for Nonuniform CSPs* (FOCS 2017;
  arXiv:1703.03021) were not directly inspected in full text and were not added to
  `references.bib`, so no exact theorem or page locator from either paper is claimed.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.exactCSPSAT_dichotomy_of_finite`: criterion-based finite-domain CSP
  dichotomy splitting on `HasWNUOnCore arity sem` between native `P` and native `NPComplete`.
* `Cslib.Complexity.FinCSP.exactCSPSAT_mem_P_or_npComplete`: unconditional `P`-or-`NPComplete`
  corollary for every fixed finite constraint language over a finite domain.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

public section

/-- **The Bulatov–Zhuk finite-domain CSP dichotomy.** For every fixed finite constraint language
over a finite domain `D`, `ExactCSPSAT D arity sem` is in native `P (encCSP encRel encNat)` when
`HasWNUOnCore arity sem` holds (with template-dependent constants separate from instance size),
and is native `NPComplete` (polynomial-time many-one reductions; the full log-space reduction
endpoint remains open) otherwise. Combines `exactCSPSAT_mem_P_of_hasWNUOnCore` and
`npComplete_of_not_hasWNUOnCore`. -/
theorem exactCSPSAT_dichotomy_of_finite {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    (HasWNUOnCore arity sem →
      ExactCSPSAT D arity sem ∈ P (encCSP encRel encNat)) ∧
    (¬ HasWNUOnCore arity sem →
      NPComplete (encCSP encRel encNat) (ExactCSPSAT D arity sem)) := by
  exact ⟨exactCSPSAT_mem_P_of_hasWNUOnCore encRel arity sem,
    npComplete_of_not_hasWNUOnCore encRel arity sem⟩

/-- Every fixed finite-domain CSP is in native `P` or is native `NPComplete`, without assuming
`P ≠ NP`. `exactCSPSAT_dichotomy_of_finite` supplies the explicit `HasWNUOnCore` criterion. -/
theorem exactCSPSAT_mem_P_or_npComplete {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ExactCSPSAT D arity sem ∈ P (encCSP encRel encNat) ∨
      NPComplete (encCSP encRel encNat) (ExactCSPSAT D arity sem) := by
  have ⟨hP, hNP⟩ := exactCSPSAT_dichotomy_of_finite encRel arity sem
  exact (Classical.em (HasWNUOnCore arity sem)).imp hP hNP

end

/-! ### Inline non-vacuity and boundary witnesses -/

/-- Boundary witness: `exactCSPSAT_dichotomy_of_finite` places every template over the empty domain
`Empty` and every template over the singleton domain `Unit` in native `P` (including nullary and
empty relations). -/
private example {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (semE : Rel → List Empty → Bool) (semU : Rel → List Unit → Bool) :
    ExactCSPSAT Empty arity semE ∈ P (encCSP encRel encNat) ∧
    ExactCSPSAT Unit arity semU ∈ P (encCSP encRel encNat) :=
  ⟨(exactCSPSAT_dichotomy_of_finite encRel arity semE).1 (hasWNUOnCore_of_subsingleton _ _),
    (exactCSPSAT_dichotomy_of_finite encRel arity semU).1 (hasWNUOnCore_of_subsingleton _ _)⟩

/-- Boundary witness: the empty relation alphabet lies in native `P` over any finite
(universe-polymorphic) domain `D`. -/
private example {D : Type*} [Finite D] (encRel : Empty ↪ List Bool)
    (arity : Empty → ℕ) (sem : Empty → List D → Bool) :
    ExactCSPSAT D arity sem ∈ P (encCSP encRel encNat) :=
  (exactCSPSAT_dichotomy_of_finite encRel arity sem).1 (hasWNUOnCore_of_isEmpty_rel _ _)

/-- Non-vacuity witness (tractable branch): Boolean disequality (2-coloring, a genuine
two-element core) admits ternary parity as an idempotent WNU polymorphism, so
`exactCSPSAT_dichotomy_of_finite` places it in native `P`. -/
private example :
    let arity : Unit → ℕ := fun _ => 2
    let sem : Unit → List Bool → Bool := fun _ l =>
      match l with | [a, b] => a != b | _ => false
    ExactCSPSAT Bool arity sem ∈ P (encCSP encUnit encNat) := by
  intro arity sem
  let w : (Fin 3 → Bool) → Bool := fun x => xor (x 0) (xor (x 1) (x 2))
  have hw_sem : ∀ a b : Fin 3 → Bool, (∀ i, (a i != b i) = true) → (w a != w b) = true := by
    have hbool : ∀ a0 b0 a1 b1 a2 b2 : Bool,
        (a0 != b0) = true → (a1 != b1) = true → (a2 != b2) = true →
        (xor a0 (xor a1 a2) != xor b0 (xor b1 b2)) = true := by
      decide
    exact fun a b h => hbool _ _ _ _ _ _ (h 0) (h 1) (h 2)
  refine (exactCSPSAT_dichotomy_of_finite encUnit arity sem).1
    ⟨id, fun _ => Cslib.Logic.isPolymorphism_projection (0 : Fin 1) _, ?_,
      3, fun x => ⟨w (fun i => (x i).val), ⟨_, rfl⟩⟩, by decide, ?_, ?_, ?_⟩
  · intro e he
    have hstep := CSP.mem_relation_iff.mp <| he ()
      (fun _ i => if i = 0 then ⟨false, ⟨false, rfl⟩⟩ else ⟨true, ⟨true, rfl⟩⟩)
      fun _ => CSP.mem_relation_iff.mpr rfl
    simp only [arity, restrictSem, sem, List.ofFn_succ, Fin.isValue, ↓reduceIte,
      List.ofFn_zero, List.map_cons, List.map_nil] at hstep
    have hne : (e ⟨false, ⟨false, rfl⟩⟩).val ≠ (e ⟨true, ⟨true, rfl⟩⟩).val :=
      bne_iff_ne.mp hstep
    have hinj : Function.Injective e := by
      rintro ⟨x, _⟩ ⟨y, _⟩ hxy
      cases x <;> cases y <;> first
        | rfl
        | exact (hne (congrArg Subtype.val hxy)).elim
        | exact (hne (congrArg Subtype.val hxy).symm).elim
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
  · intro _ a ha
    rw [CSP.mem_relation_iff]
    simp only [arity, restrictSem, sem, List.ofFn_succ, Fin.isValue, List.ofFn_zero,
      List.map_cons, List.map_nil]
    refine hw_sem (fun j => (a j 0).val) (fun j => (a j 1).val) fun j => ?_
    have hj := CSP.mem_relation_iff.mp (ha j)
    simpa only [arity, restrictSem, sem, List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one,
      List.ofFn_zero, List.map_cons, List.map_nil] using hj
  · rintro ⟨x, _⟩
    exact Subtype.ext (by cases x <;> rfl)
  · rintro ⟨x, _⟩ ⟨y, _⟩ i j
    refine Subtype.ext ?_
    revert x y i j
    decide

/-- Non-vacuity witness (NP-complete branch): positive 1-in-3 SAT over `Bool` has no idempotent
WNU polymorphism on its core (every unary endomorphism is `id`, and an inductive partition argument
forces every indicator to evaluate to `false`), so `exactCSPSAT_dichotomy_of_finite` proves it is
native `NPComplete`. -/
private example :
    let arity : Unit → ℕ := fun _ => 3
    let sem : Unit → List Bool → Bool := fun _ l =>
      match l with
      | [true, false, false] | [false, true, false] | [false, false, true] => true
      | _ => false
    NPComplete (encCSP encUnit encNat) (ExactCSPSAT Bool arity sem) := by
  intro arity sem
  refine (exactCSPSAT_dichotomy_of_finite encUnit arity sem).2 ?_
  rintro ⟨r, hr, _, k, w, hk, hw, hidem, hwnu⟩
  have hr_id : ∀ b : Bool, r b = b := by
    have h1 := CSP.mem_relation_iff.mp <|
      hr () (fun _ => ![true, false, false]) fun _ => CSP.mem_relation_iff.mpr rfl
    simp only [arity, sem, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, List.ofFn_zero] at h1
    intro b
    cases hrf : r false <;> cases hrt : r true <;> cases b <;> simp [hrf, hrt] at h1 ⊢
  have hmem (b : Bool) : b ∈ Set.range r := ⟨b, hr_id b⟩
  let w' (x : Fin k → Bool) : Bool := (w fun i => ⟨x i, hmem (x i)⟩).val
  let χ (S : Finset (Fin k)) : Fin k → Bool := fun j => decide (j ∈ S)
  have hw_idem (b : Bool) : w' (fun _ => b) = b := congrArg Subtype.val (hidem ⟨b, hmem b⟩)
  have hw_wnu (i j : Fin k) : w' (χ {i}) = w' (χ {j}) := by
    have hsub (m : Fin k) : (fun l => (⟨χ {m} l, hmem _⟩ : Set.range r)) =
        Function.update (fun _ => ⟨false, hmem false⟩) m ⟨true, hmem true⟩ :=
      funext fun l => by by_cases h : l = m <;> simp [χ, h]
    simp only [w', hsub]
    exact congrArg Subtype.val (hwnu ⟨false, hmem false⟩ ⟨true, hmem true⟩ i j)
  have hw_part (x y z : Fin k → Bool) (hxyz : ∀ i, sem () [x i, y i, z i] = true) :
      sem () [w' x, w' y, w' z] = true := by
    have h := CSP.mem_relation_iff.mp <| hw () (fun j i => ⟨![x j, y j, z j] i, hmem _⟩)
      fun j => CSP.mem_relation_iff.mpr <| by
        simpa only [arity, restrictSem, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, List.ofFn_zero, List.map_cons, List.map_nil] using hxyz j
    simpa only [arity, restrictSem, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, List.ofFn_zero, List.map_cons, List.map_nil, w'] using h
  have hw_sing (i : Fin k) : w' (χ {i}) = false := by
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have hp := hw_part (χ {i0}) (χ {i1}) (χ ({i0, i1}ᶜ)) fun j => by
      by_cases h0 : j = i0 <;> by_cases h1 : j = i1 <;>
        simp [χ, h0, h1, i0, i1, Fin.ext_iff, sem]
    rw [hw_wnu i i0]
    rw [← hw_wnu i0 i1] at hp
    cases hb : w' (χ {i0}) <;> cases w' (χ ({i0, i1}ᶜ)) <;> simp [hb, sem] at hp ⊢
  have hw_set (S : Finset (Fin k)) : w' (χ S) = false := by
    induction S using Finset.induction_on with
    | empty => simpa [χ] using hw_idem false
    | @insert a T ha ih =>
      have hp1 := hw_part (χ T) (χ {a}) (χ (insert a T)ᶜ) fun j => by
        by_cases hja : j = a <;> by_cases hjT : j ∈ T <;> simp [χ, hja, hjT, ha, sem]
      have hp2 := hw_part (fun _ => false) (χ (insert a T)) (χ (insert a T)ᶜ) fun j => by
        by_cases hja : j = a <;> by_cases hjT : j ∈ T <;> simp [χ, hja, hjT, sem]
      rw [ih, hw_sing a] at hp1
      rw [hw_idem false] at hp2
      cases h1 : w' (χ (insert a T)ᶜ) <;> cases h2 : w' (χ (insert a T)) <;>
        simp only [h1, h2, sem, reduceCtorEq] at hp1 hp2 ⊢
  simpa [χ, hw_idem true] using hw_set Finset.univ

end Cslib.Complexity.FinCSP
