/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import CslibFrontier.Logics.Polymorphism
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.PolyTime.CSP.Boolean
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.CSP.Schaefer
import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Domain Nonuniform Constraint Satisfaction Problems

This module defines finite-domain nonuniform constraint satisfaction problems `FinCSPSAT` over an
arbitrary finite domain `D` and establishes their core complexity-theoretic and algebraic
foundations in native `Cslib.Complexity`:

* Every fixed finite constraint language over a finite domain lies in native `NP`.
* Every nonempty relation preserved by all positive-arity polymorphisms of a constraint language
  admits a primitive-positive definition with equality over that language (finite-domain Inv–Pol
  correspondence).
* Equality constraints can be contracted in polynomial time via a deterministic connected-component
  representative table `eqRepTable`.
* Every constraint language over a nonempty finite domain retracts to an equisatisfiable core, and
  every finite constraint language over a two-element domain satisfies an unconditional
  `P ∨ NPComplete` dichotomy.

## Main definitions

* `Cslib.Complexity.FinCSP.FinCSPSAT`: exact-arity finite-domain CSP satisfiability.
* `Cslib.Complexity.FinCSP.langRelation`, `HasLangPolymorphism`: constraint relations and
  polymorphisms of a constraint language.
* `Cslib.Complexity.FinCSP.PPDefEq`: equality-allowing primitive-positive gadget.
* `Cslib.Complexity.FinCSP.eqStep`, `eqRepTable`, `EdgeAdj`: polynomial-time
  connected-component equality contraction.
* `Cslib.Complexity.FinCSP.IsCore`: bijective-endomorphism core predicate.

## Main results

* `finCSPSAT_mem_NP`: native `NP` membership for arbitrary finite-domain CSPs.
* `exists_ppDefEq_of_polymorphisms`: finite-domain Inv–Pol primitive-positive definability with
  equality.
* `eqRepTable_props`, `eqRepTable_getD_eq_iff`, `computableInPolyTime_eqRepTable`: soundness,
  completeness, and polynomial-time computability of connected-component equality contraction.
* `exists_core_retract`: core retraction with identical satisfiable instances.
* `finCSPSAT_mem_P_or_npComplete_of_card_two`: two-element finite-domain CSP dichotomy.
-/

public section

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Finite-domain CSPs and polymorphisms -/

/-- Exact-arity satisfiability problem `CSP(Γ)` over a domain `D` for a constraint language given
by relation symbols `Rel`, arities `arity`, and list semantics `sem`. -/
def FinCSPSAT (D : Type*) {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    Set (CSP Rel ℕ) :=
  {F | F.WellFormed arity ∧ F.Satisfiable sem}

/-- Membership in `FinCSPSAT`. -/
theorem mem_finCSPSAT_iff {D : Type*} {Rel : Type} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {F : CSP Rel ℕ} :
    F ∈ FinCSPSAT D arity sem ↔ F.WellFormed arity ∧ F.Satisfiable sem :=
  Iff.rfl

/-- The `arity r`-ary relation denoted by symbol `r` in a constraint language over `D`. -/
def langRelation {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) (r : Rel) :
    Set (Fin (arity r) → D) :=
  {a | sem r (List.ofFn a) = true}

/-- Membership in `langRelation`. -/
theorem mem_langRelation_iff {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {r : Rel} {a : Fin (arity r) → D} :
    a ∈ langRelation arity sem r ↔ sem r (List.ofFn a) = true :=
  Iff.rfl

/-- An operation `f : (J → D) → D` is a polymorphism of a constraint language `(arity, sem)` if
it preserves `langRelation arity sem r` for every `r : Rel`. -/
def HasLangPolymorphism {D Rel J : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (f : (J → D) → D) : Prop :=
  ∀ r : Rel, IsPolymorphism f (langRelation arity sem r)

/-- Characterization of `HasLangPolymorphism`. -/
theorem hasLangPolymorphism_iff {D Rel J : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    {f : (J → D) → D} :
    HasLangPolymorphism arity sem f ↔ ∀ r : Rel, IsPolymorphism f (langRelation arity sem r) :=
  Iff.rfl


/-! ### Native `NP` membership for arbitrary finite-domain CSPs -/

section MemNP

/-- Pack a list of digits `< B` into a single natural number in base `B`. -/
private def packTuple (B : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc x ↦ acc * B + x) 0

private theorem packTuple_foldl_eq (B acc : ℕ) (l : List ℕ) :
    l.foldl (fun a x ↦ a * B + x) acc = acc * B ^ l.length + packTuple B l := by
  induction l generalizing acc with
  | nil => simp [packTuple]
  | cons d tl ih =>
    rw [List.foldl_cons, ih]
    conv_rhs => rw [packTuple, List.foldl_cons, Nat.zero_mul, Nat.zero_add, ih d]
    rw [List.length_cons, pow_succ']
    ring

private theorem packTuple_lt_pow {B : ℕ} (l : List ℕ) (hl : ∀ x ∈ l, x < B) :
    packTuple B l < B ^ l.length := by
  induction l with
  | nil => simp [packTuple]
  | cons d tl ih =>
    have hd : d < B := hl d (List.mem_cons_self ..)
    have htl : packTuple B tl < B ^ tl.length := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    rw [packTuple, List.foldl_cons, Nat.zero_mul, Nat.zero_add, packTuple_foldl_eq,
      List.length_cons, pow_succ']
    have h1 : d * B ^ tl.length + packTuple B tl < d * B ^ tl.length + B ^ tl.length :=
      Nat.add_lt_add_left htl _
    have h2 : (d + 1) * B ^ tl.length ≤ B * B ^ tl.length :=
      Nat.mul_le_mul_right _ hd
    linarith

private theorem packTuple_inj {B : ℕ} {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (h₁ : ∀ x ∈ l₁, x < B) (h₂ : ∀ x ∈ l₂, x < B)
    (heq : packTuple B l₁ = packTuple B l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ha : a < B := h₁ a (List.mem_cons_self ..)
      have hb : b < B := h₂ b (List.mem_cons_self ..)
      have hB : 0 < B := Nat.pos_of_ne_zero (by omega)
      have ht₁ : packTuple B t₁ < B ^ t₁.length :=
        packTuple_lt_pow t₁ fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx)
      have ht₂ : packTuple B t₂ < B ^ t₂.length :=
        packTuple_lt_pow t₂ fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)
      rw [packTuple, packTuple, List.foldl_cons, List.foldl_cons, Nat.zero_mul, Nat.zero_add,
        Nat.zero_add, packTuple_foldl_eq, packTuple_foldl_eq] at heq
      rw [hlen] at ht₁ heq
      have hpow : 0 < B ^ t₂.length := Nat.pow_pos hB
      have hab : a = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (a + 1) * B ^ t₂.length ≤ b * B ^ t₂.length :=
            Nat.mul_le_mul_right _ hlt
          nlinarith
        · have : (b + 1) * B ^ t₂.length ≤ a * B ^ t₂.length :=
            Nat.mul_le_mul_right _ hgt
          nlinarith
      subst hab
      have htail : packTuple B t₁ = packTuple B t₂ := by omega
      exact congrArg (a :: ·) (ih hlen (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)) htail)

/-- Every fixed finite constraint language over a finite domain `D` has its exact-arity CSP
decision problem in native `NP`. -/
theorem finCSPSAT_mem_NP {D : Type*} [Finite D] [Nonempty D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    FinCSPSAT D arity sem ∈ NP (encCSP encRel encNat) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let B : ℕ := Fintype.card D
  have hB : 0 < B := Fintype.card_pos
  let K : ℕ := Finset.univ.sup arity
  let eD : D ≃ Fin B := Fintype.equivFin D
  let d₀ : D := Classical.arbitrary D
  let decD : ℕ → D := fun k ↦ if h : k < B then eD.symm ⟨k, h⟩ else d₀
  let M : ℕ := B ^ K + 1
  let encFinM : Fin M ↪ List Bool :=
    ⟨fun i ↦ encUnary i.val, fun i j h ↦ Fin.ext (encUnary.injective h)⟩
  let table : Rel × Fin M → Bool := fun ⟨r, code⟩ ↦
    decide (∃ t : Fin (arity r) → Fin B,
      packTuple B (List.ofFn fun i ↦ (t i).val) = code.val ∧
      sem r (List.ofFn fun i ↦ eD.symm (t i)) = true)
  let packCapped : List ℕ → ℕ := fun l ↦
    min ((l.take K).foldl (fun acc x ↦ min (acc * B + min x B) (B ^ K)) 0) (B ^ K)
  have hpack_eq : ∀ l : List ℕ, l.length ≤ K → (∀ x ∈ l, x < B) →
      packCapped l = packTuple B l := by
    intro l hlen hl
    have htake : l.take K = l := List.take_of_length_le hlen
    have hfold : ∀ (ls : List ℕ) (acc : ℕ), (∀ x ∈ ls, x < B) →
        acc * B ^ ls.length + packTuple B ls ≤ B ^ K →
        ls.foldl (fun a x ↦ min (a * B + min x B) (B ^ K)) acc =
          ls.foldl (fun a x ↦ a * B + x) acc := by
      intro ls
      induction ls with
      | nil => intro _ _ _; rfl
      | cons d tl ih =>
        intro acc hls hbound
        simp only [List.length_cons] at hbound
        have hd : d < B := hls d (List.mem_cons_self ..)
        have htl : ∀ x ∈ tl, x < B := fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)
        have hstep : acc * B + d ≤ B ^ K := by
          have h1 : (acc * B + d) * B ^ tl.length + packTuple B tl =
              acc * B ^ (tl.length + 1) + packTuple B (d :: tl) := by
            conv_rhs => rw [packTuple, List.foldl_cons, Nat.zero_mul, Nat.zero_add,
              packTuple_foldl_eq]
            rw [pow_succ']
            ring
          have hle1 : acc * B + d ≤ (acc * B + d) * B ^ tl.length :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
          omega
        simp only [List.foldl_cons, min_eq_left hd.le, min_eq_left hstep]
        refine ih (acc * B + d) htl ?_
        have h1 : (acc * B + d) * B ^ tl.length + packTuple B tl =
            acc * B ^ (tl.length + 1) + packTuple B (d :: tl) := by
          conv_rhs => rw [packTuple, List.foldl_cons, Nat.zero_mul, Nat.zero_add,
            packTuple_foldl_eq]
          rw [pow_succ']
          ring
        linarith
    have hlt : packTuple B l < B ^ K :=
      (packTuple_lt_pow l hl).trans_le (Nat.pow_le_pow_right hB hlen)
    simp only [packCapped, htake]
    rw [hfold l 0 hl (by simpa using hlt.le)]
    exact min_eq_left hlt.le
  let checkConstraint : (CSP Rel ℕ × List ℕ) × Constraint Rel ℕ → Bool := fun ⟨⟨F, vals⟩, c⟩ ↦
    let codes := c.scope.map fun v ↦ vals.getD (F.distinctVars.idxOf v) 0
    codes.all (fun k ↦ decide (k < B)) &&
      table (c.rel, ⟨packCapped codes, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  let check : CSP Rel ℕ × List ℕ → Bool := fun ⟨F, vals⟩ ↦
    CSP.validArity arity F && F.all fun c ↦ checkConstraint ((F, vals), c)
  have hpack_poly : ComputableInPolyTime packCapped (encList encUnary) encUnary := by
    have hstep : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ min (p.1 * B + min p.2 B) (B ^ K))
        (encPair encUnary encUnary) encUnary := by
      have h1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 * B)
          (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.fst _ _).prod (.const B))
      have h2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ min p.2 B)
          (encPair encUnary encUnary) encUnary :=
        ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.snd _ _).prod (.const B))
      have h3 := ComputableInPolyTime.unary_add.comp (h1.prod h2)
      exact ComputableInPolyTime.unary_min.comp (h3.prod (.const (B ^ K)))
    have hfold : ComputableInPolyTime
        (fun l : List ℕ ↦ (l.take K).foldl (fun acc x ↦ min (acc * B + min x B) (B ^ K)) 0)
        (encList encUnary) encUnary :=
      ComputableInPolyTime.foldl'
        (ComputableInPolyTime.listTakeWithInput ComputableInPolyTime.id' (.const K))
        (.const 0) hstep (B := fun _ ↦ B ^ K) (.const (B ^ K)) (fun l i _ ↦ by
          have hle : ∀ (ls : List ℕ) (acc : ℕ), acc ≤ B ^ K →
              ls.foldl (fun a x ↦ min (a * B + min x B) (B ^ K)) acc ≤ B ^ K := by
            intro ls
            induction ls with
            | nil => intro acc hacc; exact hacc
            | cons _ _ ih => intro acc _; exact ih _ (Nat.min_le_right _ _)
          simpa using hle ((l.take K).take i) 0 (Nat.zero_le _))
    exact ComputableInPolyTime.unary_min.comp (hfold.prod (.const (B ^ K)))
  have htable_poly : ComputableInPolyTime
      (fun p : Rel × ℕ ↦ table (p.1, ⟨min p.2 (B ^ K), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))
      (encPair encRel encUnary) encBool := by
    have hfin : ComputableInPolyTime table (encPair encRel encFinM) encBool :=
      ComputableInPolyTime.of_finite table
    have hmap : ComputableInPolyTime
        (fun p : Rel × ℕ ↦ (p.1, (⟨min p.2 (B ^ K),
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin M)))
        (encPair encRel encUnary) (encPair encRel encFinM) := by
      have hmin : ComputableInPolyTime (fun p : Rel × ℕ ↦ min p.2 (B ^ K))
          (encPair encRel encUnary) encUnary :=
        ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.snd _ _).prod (.const (B ^ K)))
      exact (ComputableInPolyTime.fst encRel encUnary |>.prod hmin).of_enc_eq fun p ↦ by
        simp [encPair, encFinM]
    exact hfin.comp hmap
  have hcodes_poly : ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List ℕ) × Constraint Rel ℕ ↦
        p.2.scope.map fun v ↦ p.1.2.getD (p.1.1.distinctVars.idxOf v) 0)
      (encPair (encPair (encCSP encRel encNat) (encList encUnary))
        (encConstraint encRel encNat)) (encList encUnary) := by
    have hdv : ComputableInPolyTime
        (fun p : (CSP Rel ℕ × List ℕ) × Constraint Rel ℕ ↦ p.1.1.distinctVars)
        (encPair (encPair (encCSP encRel encNat) (encList encUnary))
          (encConstraint encRel encNat)) (encList encNat) :=
      (Cslib.Complexity.CSP.computableInPolyTime_distinctVars encRel encNat).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hscope : ComputableInPolyTime
        (fun p : (CSP Rel ℕ × List ℕ) × Constraint Rel ℕ ↦ p.2.scope)
        (encPair (encPair (encCSP encRel encNat) (encList encUnary))
          (encConstraint encRel encNat)) (encList encNat) :=
      encConstraint_scope_polyTime (ComputableInPolyTime.snd _ _)
    refine ComputableInPolyTime.mapWithInput hscope ?_
    have hidx : ComputableInPolyTime
        (fun q : ((CSP Rel ℕ × List ℕ) × Constraint Rel ℕ) × ℕ ↦
          q.1.1.1.distinctVars.idxOf q.2)
        (encPair (encPair (encPair (encCSP encRel encNat) (encList encUnary))
          (encConstraint encRel encNat)) encNat) encUnary :=
      (ComputableInPolyTime.idxOf encNat).comp
        ((hdv.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    have hvals : ComputableInPolyTime
        (fun q : ((CSP Rel ℕ × List ℕ) × Constraint Rel ℕ) × ℕ ↦ q.1.1.2)
        (encPair (encPair (encPair (encCSP encRel encNat) (encList encUnary))
          (encConstraint encRel encNat)) encNat) (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.listGetDWithInput hvals hidx 0
  have hcc_poly : ComputableInPolyTime checkConstraint
      (encPair (encPair (encCSP encRel encNat) (encList encUnary))
        (encConstraint encRel encNat)) encBool := by
    have hall : ComputableInPolyTime
        (fun p : (CSP Rel ℕ × List ℕ) × Constraint Rel ℕ ↦
          (p.2.scope.map fun v ↦ p.1.2.getD (p.1.1.distinctVars.idxOf v) 0).all
            fun k ↦ decide (k < B))
        (encPair (encPair (encCSP encRel encNat) (encList encUnary))
          (encConstraint encRel encNat)) encBool := by
      refine ComputableInPolyTime.allWithInput hcodes_poly ?_
      exact ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.snd _ _).prod (.const B))
    have hrel : ComputableInPolyTime
        (fun p : (CSP Rel ℕ × List ℕ) × Constraint Rel ℕ ↦ p.2.rel)
        (encPair (encPair (encCSP encRel encNat) (encList encUnary))
          (encConstraint encRel encNat)) encRel :=
      encConstraint_rel_polyTime (ComputableInPolyTime.snd _ _)
    have htab : ComputableInPolyTime
        (fun p : (CSP Rel ℕ × List ℕ) × Constraint Rel ℕ ↦
          table (p.2.rel, ⟨packCapped (p.2.scope.map fun v ↦
            p.1.2.getD (p.1.1.distinctVars.idxOf v) 0),
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))
        (encPair (encPair (encCSP encRel encNat) (encList encUnary))
          (encConstraint encRel encNat)) encBool := by
      have hcomp := htable_poly.comp (hrel.prod (hpack_poly.comp hcodes_poly))
      refine hcomp.of_enc_eq fun p ↦ ?_
      dsimp only [Function.comp_apply]
      exact congrArg (fun x : Fin M ↦ encBool (table (p.2.rel, x)))
        (Fin.ext (min_eq_left (Nat.min_le_right _ _)).symm)
    exact ComputableInPolyTime.bool_and' hall htab
  have hcheck_poly : ComputableInPolyTime check
      (encPair (encCSP encRel encNat) (encList encUnary)) encBool := by
    have hval : ComputableInPolyTime (fun p : CSP Rel ℕ × List ℕ ↦ CSP.validArity arity p.1)
        (encPair (encCSP encRel encNat) (encList encUnary)) encBool :=
      (Cslib.Complexity.CSP.computableInPolyTime_validArity encRel arity).comp
        (ComputableInPolyTime.fst _ _)
    have hall : ComputableInPolyTime
        (fun p : CSP Rel ℕ × List ℕ ↦ p.1.all fun c ↦ checkConstraint (p, c))
        (encPair (encCSP encRel encNat) (encList encUnary)) encBool :=
      ComputableInPolyTime.allWithInput (ComputableInPolyTime.fst _ _) hcc_poly
    exact ComputableInPolyTime.bool_and' hval hall
  let pBound : Polynomial ℕ := Polynomial.C (2 * B + 1) * Polynomial.X
  refine mem_NP_of_check (p := pBound) (Decoder.list Decoder.unary) hcheck_poly ?_ ?_
  · intro F vals hchk
    simp only [check, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true] at hchk
    obtain ⟨hwf, hcons⟩ := hchk
    refine ⟨hwf, fun v ↦ decD (vals.getD (F.distinctVars.idxOf v) 0), ?_⟩
    rw [CSP.eval, List.all_eq_true]
    intro c hc
    have hcc := hcons c hc
    simp only [checkConstraint, table, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcc
    obtain ⟨hbd, ⟨t, hpack, hsem⟩⟩ := hcc
    have hlen : c.scope.length = arity c.rel := hwf c hc
    have hleK : (c.scope.map fun v ↦ vals.getD (F.distinctVars.idxOf v) 0).length ≤ K := by
      rw [List.length_map, hlen]
      exact Finset.le_sup (Finset.mem_univ c.rel)
    rw [hpack_eq _ hleK hbd] at hpack
    have hlistEq : List.ofFn (fun i : Fin (arity c.rel) ↦ (t i).val) =
        c.scope.map fun v ↦ vals.getD (F.distinctVars.idxOf v) 0 :=
      packTuple_inj (by simp [hlen]) (fun x hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (t i).isLt) hbd hpack
    have hmapEq : c.scope.map (fun v ↦ decD (vals.getD (F.distinctVars.idxOf v) 0)) =
        List.ofFn (fun i : Fin (arity c.rel) ↦ eD.symm (t i)) := by
      have h1 : c.scope.map (fun v ↦ decD (vals.getD (F.distinctVars.idxOf v) 0)) =
          (c.scope.map fun v ↦ vals.getD (F.distinctVars.idxOf v) 0).map decD := by
        rw [List.map_map]; rfl
      rw [h1, ← hlistEq, List.map_ofFn]
      congr 1
      funext i
      simp [decD, (t i).isLt]
    rw [Constraint.eval, hmapEq]
    exact hsem
  · intro F ⟨hwf, σ, hσ⟩
    let vals : List ℕ := F.distinctVars.map fun v ↦ (eD (σ v)).val
    refine ⟨vals, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true]
      refine ⟨hwf, fun c hc ↦ ?_⟩
      simp only [checkConstraint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      have hlookup : ∀ v ∈ c.scope, vals.getD (F.distinctVars.idxOf v) 0 = (eD (σ v)).val := by
        intro v hv
        have hmem : v ∈ F.distinctVars :=
          CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
        have hlt : F.distinctVars.idxOf v < F.distinctVars.length :=
          List.idxOf_lt_length_iff.mpr hmem
        have hlt' : F.distinctVars.idxOf v < vals.length := by simpa [vals] using hlt
        rw [List.getD_eq_getElem _ _ hlt']
        simp [vals, List.getElem_idxOf hlt]
      have hbd : ∀ k ∈ c.scope.map (fun v ↦ vals.getD (F.distinctVars.idxOf v) 0), k < B := by
        intro k hk
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
        rw [hlookup v hv]
        exact (eD (σ v)).isLt
      refine ⟨hbd, ?_⟩
      have hlen : c.scope.length = arity c.rel := hwf c hc
      have hleK : (c.scope.map fun v ↦ vals.getD (F.distinctVars.idxOf v) 0).length ≤ K := by
        rw [List.length_map, hlen]
        exact Finset.le_sup (Finset.mem_univ c.rel)
      simp only [table, decide_eq_true_eq]
      rw [hpack_eq _ hleK hbd]
      let t : Fin (arity c.rel) → Fin B :=
        fun i ↦ eD (σ (c.scope[i.val]'(hlen.symm ▸ i.isLt)))
      refine ⟨t, ?_, ?_⟩
      · congr 1
        refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
        simp only [List.getElem_ofFn, List.getElem_map]
        exact (hlookup _ (List.getElem_mem _)).symm
      · have heval := (List.all_eq_true.mp hσ) c hc
        have hlist : List.ofFn (fun i : Fin (arity c.rel) ↦ eD.symm (t i)) =
            c.scope.map σ := by
          refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
          simp [t]
        simpa [Constraint.eval, hlist] using heval
    · have hlenVals : vals.length ≤ (encCSP encRel encNat F).length := by
        have h1 : vals.length = F.distinctVars.length := List.length_map _
        have h2 : F.distinctVars.length = F.numVars := CSP.length_distinctVars F
        have h3 : F.numVars ≤ F.vars.length := List.toFinset_card_le F.vars
        have h4 : F.vars.length ≤ (encCSP encRel encNat F).length := by
          have hgen : ∀ G : CSP Rel ℕ, G.vars.length ≤ (encCSP encRel encNat G).length := by
            intro G
            induction G with
            | nil => simp [CSP.vars]
            | cons c tl ih =>
              have hcLen : c.scope.length ≤ (encConstraint encRel encNat c).length := by
                have hsc := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
                  c.scope
                rw [encConstraint_apply, length_encPair]
                dsimp only
                omega
              have hcons : (encCSP encRel encNat (c :: tl)).length =
                  2 * (encConstraint encRel encNat c).length + 1 +
                    (encCSP encRel encNat tl).length := by
                simp [encCSP, encList_cons, length_frame]
              have hvars : (CSP.vars (c :: tl)).length = c.scope.length + (CSP.vars tl).length := by
                simp [CSP.vars]
              omega
          exact hgen F
        omega
      have hbound := length_encList_le encUnary vals (b := B) fun k hk ↦ by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hk
        simp only [encUnary_apply, List.length_replicate]
        exact (eD (σ v)).isLt.le
      simp only [pBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [Nat.mul_comm]
      exact hbound.trans (Nat.mul_le_mul_right _ hlenVals)

end MemNP

/-! ### Finite Inv–Pol primitive-positive definability with equality -/

/-- An equality-allowing primitive-positive gadget defining a relation `R ⊆ D^n` over a
constraint language `(arity, sem)`. -/
structure PPDefEq {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {n : ℕ} (R : Set (Fin n → D)) where
  /-- Pairs of free coordinates equated in the primitive-positive formula. -/
  eqPairs : List (Fin n × Fin n)
  /-- Number of existentially quantified auxiliary variables. -/
  numAux : ℕ
  /-- Finite conjunction over free and auxiliary variables. -/
  body : CSP Rel (Fin n ⊕ Fin numAux)
  /-- Every constraint has its exact declared arity. -/
  wellFormed : body.WellFormed arity
  /-- Exact primitive-positive defining equivalence. -/
  correct : ∀ a : Fin n → D, a ∈ R ↔
    (∀ p ∈ eqPairs, a p.1 = a p.2) ∧
    ∃ b : Fin numAux → D, body.eval sem (Sum.elim a b) = true

/-- **Finite Inv–Pol Galois Connection**:
Over any finite domain `D` and any (possibly infinite) constraint language `(arity, sem)`, every
nonempty relation `R` preserved by all positive-arity polymorphisms of `(arity, sem)` has a finite
equality-allowing primitive-positive definition over `(arity, sem)`.
-/
theorem exists_ppDefEq_of_polymorphisms {D Rel : Type*} [Finite D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) {n : ℕ} (R : Set (Fin n → D))
    (hne : R.Nonempty)
    (hinv : ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → D) → D,
      HasLangPolymorphism arity sem f → IsPolymorphism f R) :
    Nonempty (PPDefEq arity sem R) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Nonempty R := hne.to_subtype
  let C := R → D
  let _ : Fintype C := Fintype.ofFinite C
  let col : Fin n → C := fun i t ↦ t.val i
  let eqPairs : List (Fin n × Fin n) :=
    (Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2).toList
  have hmemEq : ∀ p : Fin n × Fin n, p ∈ eqPairs ↔ col p.1 = col p.2 := by
    intro p; simp [eqPairs]
  let bad : Finset (C → D) := Finset.univ.filter fun f : C → D ↦ ¬ HasLangPolymorphism arity sem f
  have hbadWit : ∀ f : bad, ∃ (r : Rel) (scope : Fin (arity r) → C),
      (∀ t : R, sem r (List.ofFn fun i ↦ scope i t) = true) ∧
      sem r (List.ofFn fun i ↦ f.val (scope i)) = false := by
    intro ⟨f, hf⟩
    have hnot : ¬ HasLangPolymorphism arity sem f := (Finset.mem_filter.mp hf).2
    unfold HasLangPolymorphism IsPolymorphism langRelation at hnot
    push Not at hnot
    obtain ⟨r, mat, hmat, hfail⟩ := hnot
    refine ⟨r, fun i t ↦ mat t i, fun t ↦ hmat t, Bool.eq_false_iff.mpr hfail⟩
  choose witRel witScope hwitGood hwitBad using hbadWit
  let bodyC : CSP Rel C :=
    bad.attach.toList.map fun fb ↦ ⟨witRel fb, List.ofFn (witScope fb)⟩
  have hwfC : bodyC.WellFormed arity := by
    intro c hc
    obtain ⟨fb, _, rfl⟩ := List.mem_map.mp hc
    simp
  have hevalC : ∀ f : C → D, bodyC.eval sem f = true ↔ HasLangPolymorphism arity sem f := by
    intro f
    constructor
    · intro h
      by_contra hnot
      have hfb : f ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hnot⟩
      have hc : (⟨witRel ⟨f, hfb⟩, List.ofFn (witScope ⟨f, hfb⟩)⟩ : Constraint Rel C) ∈ bodyC :=
        List.mem_map.mpr ⟨⟨f, hfb⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have htrue := (List.all_eq_true.mp h) _ hc
      simp only [Constraint.eval, List.map_ofFn] at htrue
      exact Bool.false_ne_true ((hwitBad ⟨f, hfb⟩).symm.trans htrue)
    · intro hf
      rw [CSP.eval, List.all_eq_true]
      intro c hc
      obtain ⟨fb, _, rfl⟩ := List.mem_map.mp hc
      simp only [Constraint.eval, List.map_ofFn]
      exact hf (witRel fb) (fun t i ↦ witScope fb i t) (hwitGood fb)
  let eC := Fintype.equivFin C
  let port : C → Fin n ⊕ Fin (Fintype.card C) := fun c ↦
    if h : ∃ i : Fin n, col i = c then Sum.inl h.choose else Sum.inr (eC c)
  refine ⟨⟨eqPairs, Fintype.card C, bodyC.relabel port, ?_, ?_⟩⟩
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa [Constraint.relabel] using hwfC d hd
  · intro a
    constructor
    · intro ha
      refine ⟨fun p hp ↦ congrFun ((hmemEq p).mp hp) ⟨a, ha⟩,
        fun j ↦ (eC.symm j) ⟨a, ha⟩, ?_⟩
      rw [CSP.eval_relabel]
      have heq : (Sum.elim a fun j ↦ (eC.symm j) ⟨a, ha⟩) ∘ port =
          fun c : C ↦ c ⟨a, ha⟩ := by
        funext c
        simp only [Function.comp_apply, port]
        split_ifs with h
        · exact congrFun h.choose_spec ⟨a, ha⟩
        · simp
      rw [heq, hevalC]
      intro r
      exact isPolymorphism_projection (⟨a, ha⟩ : R) _
    · rintro ⟨heq, b, hb⟩
      rw [CSP.eval_relabel] at hb
      let f : C → D := (Sum.elim a b) ∘ port
      have hf : HasLangPolymorphism arity sem f := (hevalC f).mp hb
      let eR := Fintype.equivFin R
      let g : (Fin (Fintype.card R) → D) → D := fun v ↦ f (v ∘ eR)
      have hg : HasLangPolymorphism arity sem g := fun r mat hmat ↦
        hf r (fun t ↦ mat (eR t)) (fun t ↦ hmat (eR t))
      have hmem := hinv (Fintype.card R) Fintype.card_pos g hg
        (fun j ↦ (eR.symm j).val) (fun j ↦ (eR.symm j).property)
      have hres : (fun i : Fin n ↦ g (fun j ↦ (eR.symm j).val i)) = a := by
        funext i
        have hcol : (fun j ↦ (eR.symm j).val i) ∘ eR = col i := funext fun t ↦ by simp [col]
        change f ((fun j ↦ (eR.symm j).val i) ∘ eR) = a i
        rw [hcol]
        have hex : ∃ k : Fin n, col k = col i := ⟨i, rfl⟩
        simp only [f, Function.comp_apply, port, hex, ↓reduceDIte, Sum.elim_inl]
        exact heq (hex.choose, i) ((hmemEq _).mpr hex.choose_spec)
      rwa [hres] at hmem

/-! ### Polynomial-time connected-component equality contraction -/

section EqualityContraction

/-- One relaxation round of minimum-label propagation for connected components of an undirected
edge list `edges` on `{0, …, rep.length - 1}`. -/
def eqStep (edges : List (ℕ × ℕ)) (rep : List ℕ) : List ℕ :=
  (List.range rep.length).map fun u ↦
    edges.foldl (fun best e ↦
      if e.1 == u then
        if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
      else if e.2 == u then
        if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
      else best) (rep.getD u 0)

/-- Connected-component representative table computed by `m` rounds of minimum-label propagation
on `0, …, m - 1`. -/
def eqRepTable (m : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  (eqStep edges)^[m] (List.range m)

/-- Undirected adjacency relation on `0, …, m - 1` induced by an edge list `edges`. -/
def EdgeAdj (m : ℕ) (edges : List (ℕ × ℕ)) (u w : ℕ) : Prop :=
  u < m ∧ w < m ∧ ((u, w) ∈ edges ∨ (w, u) ∈ edges)

/-- Characterization of `EdgeAdj`. -/
theorem edgeAdj_iff {m : ℕ} {edges : List (ℕ × ℕ)} {u w : ℕ} :
    EdgeAdj m edges u w ↔ u < m ∧ w < m ∧ ((u, w) ∈ edges ∨ (w, u) ∈ edges) :=
  Iff.rfl

private theorem eqStep_length (edges : List (ℕ × ℕ)) (rep : List ℕ) :
    (eqStep edges rep).length = rep.length := by
  simp [eqStep]

private theorem eqStep_getD_le_init (edges : List (ℕ × ℕ)) (rep : List ℕ) (u : ℕ)
    (hu : u < rep.length) :
    (eqStep edges rep).getD u 0 ≤ rep.getD u 0 := by
  have hlt : u < (eqStep edges rep).length := by simpa [eqStep_length] using hu
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [eqStep, List.getElem_map, List.getElem_range]
  have hmono : ∀ (es : List (ℕ × ℕ)) (init : ℕ),
      es.foldl (fun best e ↦
        if e.1 == u then
          if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
        else if e.2 == u then
          if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
        else best) init ≤ init := by
    intro es
    induction es with
    | nil => intro init; exact le_rfl
    | cons e tl ih =>
      intro init
      simp only [List.foldl_cons]
      split_ifs
      · exact (ih _).trans (Nat.min_le_left _ _)
      · exact ih _
      · exact (ih _).trans (Nat.min_le_left _ _)
      · exact ih _
      · exact ih _
  exact hmono edges _

private theorem eqStep_getD_le_neighbor (edges : List (ℕ × ℕ)) (rep : List ℕ) {u w : ℕ}
    (hu : u < rep.length)
    (he : (u, w) ∈ edges ∨ (w, u) ∈ edges) (hw : w < rep.length) :
    (eqStep edges rep).getD u 0 ≤ rep.getD w 0 := by
  have hlt : u < (eqStep edges rep).length := by simpa [eqStep_length] using hu
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [eqStep, List.getElem_map, List.getElem_range]
  have hfold_mono : ∀ (es : List (ℕ × ℕ)) (init : ℕ),
      es.foldl (fun best e ↦
        if e.1 == u then
          if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
        else if e.2 == u then
          if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
        else best) init ≤ init := by
    intro es
    induction es with
    | nil => intro _; exact le_rfl
    | cons e tl ih =>
      intro init
      simp only [List.foldl_cons]
      split_ifs
      · exact (ih _).trans (Nat.min_le_left _ _)
      · exact ih _
      · exact (ih _).trans (Nat.min_le_left _ _)
      · exact ih _
      · exact ih _
  have hfold_mem : ∀ (es : List (ℕ × ℕ)) (init : ℕ),
      ((u, w) ∈ es ∨ (w, u) ∈ es) →
      es.foldl (fun best e ↦
        if e.1 == u then
          if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
        else if e.2 == u then
          if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
        else best) init ≤ rep.getD w 0 := by
    intro es
    induction es with
    | nil => intro _ h; simp at h
    | cons e tl ih =>
      intro init hmem
      simp only [List.foldl_cons]
      rcases hmem with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | htl
        · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true hw]
          exact (hfold_mono tl _).trans (Nat.min_le_right _ _)
        · exact ih _ (Or.inl htl)
      · rcases List.mem_cons.mp h2 with rfl | htl
        · by_cases hwu : w = u
          · subst hwu
            simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true hw]
            exact (hfold_mono tl _).trans (Nat.min_le_right _ _)
          · have hne : (w == u) = false := beq_false_of_ne hwu
            simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true hw]
            exact (hfold_mono tl _).trans (Nat.min_le_right _ _)
        · exact ih _ (Or.inr htl)
  exact hfold_mem edges _ he

private theorem eqStep_equiv (m : ℕ) (rep : List ℕ) (edges : List (ℕ × ℕ))
    (hlen : rep.length = m)
    (heq : ∀ k < m, Relation.EqvGen (EdgeAdj m edges) k (rep.getD k 0))
    (hbd : ∀ k < m, rep.getD k 0 < m)
    {u : ℕ} (hu : u < m) :
    Relation.EqvGen (EdgeAdj m edges) u ((eqStep edges rep).getD u 0) ∧
    (eqStep edges rep).getD u 0 < m := by
  have hu' : u < rep.length := hlen.symm ▸ hu
  have hlt : u < (eqStep edges rep).length := by simpa [eqStep_length] using hu'
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [eqStep, List.getElem_map, List.getElem_range]
  have hinv : ∀ (es : List (ℕ × ℕ)) (acc : ℕ),
      (∀ e ∈ es, e ∈ edges) →
      Relation.EqvGen (EdgeAdj m edges) u acc → acc < m →
      Relation.EqvGen (EdgeAdj m edges) u
        (es.foldl (fun best e ↦
          if e.1 == u then
            if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
          else if e.2 == u then
            if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
          else best) acc) ∧
      (es.foldl (fun best e ↦
        if e.1 == u then
          if decide (e.2 < rep.length) then min best (rep.getD e.2 0) else best
        else if e.2 == u then
          if decide (e.1 < rep.length) then min best (rep.getD e.1 0) else best
        else best) acc) < m := by
    intro es
    induction es with
    | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
    | cons e tl ih =>
      rcases e with ⟨e1, e2⟩
      intro acc hsub h1 h2
      have heMem : (e1, e2) ∈ edges := hsub (e1, e2) (List.mem_cons_self ..)
      have htlSub : ∀ x ∈ tl, x ∈ edges := fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons]
      split_ifs with h1e h2lt h2e h1lt
      · have he1 : e1 = u := beq_iff_eq.mp h1e
        have he2 : e2 < m := hlen ▸ of_decide_eq_true h2lt
        rcases le_total acc (rep.getD e2 0) with hle | hle
        · rw [min_eq_left hle]; exact ih acc htlSub h1 h2
        · rw [min_eq_right hle]
          have hadj : EdgeAdj m edges u e2 := ⟨hu, he2, Or.inl (he1 ▸ heMem)⟩
          exact ih _ htlSub (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ hadj) (heq e2 he2)) (hbd e2 he2)
      · exact ih acc htlSub h1 h2
      · have he2 : e2 = u := beq_iff_eq.mp h2e
        have he1 : e1 < m := hlen ▸ of_decide_eq_true h1lt
        rcases le_total acc (rep.getD e1 0) with hle | hle
        · rw [min_eq_left hle]; exact ih acc htlSub h1 h2
        · rw [min_eq_right hle]
          have hadj : EdgeAdj m edges u e1 := ⟨hu, he1, Or.inr (he2 ▸ heMem)⟩
          exact ih _ htlSub (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ hadj) (heq e1 he1)) (hbd e1 he1)
      · exact ih acc htlSub h1 h2
      · exact ih acc htlSub h1 h2
  exact hinv edges (rep.getD u 0) (fun _ h ↦ h) (heq u hu) (hbd u hu)

/-- Loop invariants of `t` rounds of `eqStep` starting from `List.range m`: length `m`, values
`< m`, equivalence in `EdgeAdj m edges`, and monotonicity `≤ u`. -/
theorem eqRepTable_iter_props (m : ℕ) (edges : List (ℕ × ℕ)) (t : ℕ) :
    ((eqStep edges)^[t] (List.range m)).length = m ∧
    (∀ u < m, ((eqStep edges)^[t] (List.range m)).getD u 0 < m) ∧
    (∀ u < m, Relation.EqvGen (EdgeAdj m edges) u
      (((eqStep edges)^[t] (List.range m)).getD u 0)) ∧
    (∀ u < m, ((eqStep edges)^[t] (List.range m)).getD u 0 ≤ u) := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
      exact hu
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
      exact Relation.EqvGen.refl u
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_range]
  | succ t ih =>
    obtain ⟨hlen, hbd, heqv, hle⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [eqStep_length, hlen], ?_, ?_, ?_⟩
    · intro u hu
      exact (eqStep_equiv m ((eqStep edges)^[t] (List.range m)) edges hlen heqv hbd hu).2
    · intro u hu
      exact (eqStep_equiv m ((eqStep edges)^[t] (List.range m)) edges hlen heqv hbd hu).1
    · intro u hu
      have h1 := eqStep_getD_le_init edges ((eqStep edges)^[t] (List.range m)) u (hlen.symm ▸ hu)
      exact h1.trans (hle u hu)

private theorem eqRepTable_iter_path (m : ℕ) (edges : List (ℕ × ℕ)) (t : ℕ) :
    ∀ u w : ℕ, u < m → w < m →
      ∀ (path : List ℕ), path.length ≤ t →
        (∀ x ∈ path, x < m) →
        (match path with
         | [] => u = w
         | p => p.head? = some u ∧ p.getLast? = some w ∧
             ∀ i (hi : i + 1 < p.length), EdgeAdj m edges p[i] p[i + 1]) →
        ((eqStep edges)^[t] (List.range m)).getD u 0 ≤ w := by
  induction t with
  | zero =>
    intro u w hu _ path hplen _ hpath
    have hnil : path = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hplen)
    subst hnil
    dsimp at hpath
    subst hpath
    exact (eqRepTable_iter_props m edges 0).2.2.2 u hu
  | succ t ih =>
    intro u w hu hw path hplen hmem hpath
    cases path with
    | nil =>
      dsimp at hpath
      subst hpath
      exact (eqRepTable_iter_props m edges (t + 1)).2.2.2 u hu
    | cons a rest =>
      cases rest with
      | nil =>
        have hau : a = u := Option.some.inj hpath.1
        have haw : a = w := Option.some.inj hpath.2.1
        subst hau; subst haw
        exact (eqRepTable_iter_props m edges (t + 1)).2.2.2 a hu
      | cons b tl =>
        have hau : a = u := Option.some.inj hpath.1
        rcases hau with rfl
        have hb : b < m := hmem b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hadj : EdgeAdj m edges a b := hpath.2.2 0 (by simp)
        have hlenB : (b :: tl).length ≤ t := by
          simp only [List.length_cons] at hplen ⊢; omega
        have hstepB : ((eqStep edges)^[t] (List.range m)).getD b 0 ≤ w :=
          ih b w hb hw (b :: tl) hlenB
            (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
            ⟨rfl, by simpa using hpath.2.1, fun i hi ↦ hpath.2.2 (i + 1) (by simpa using hi)⟩
        have hprops := eqRepTable_iter_props m edges t
        have hstepU : ((eqStep edges)^[t + 1] (List.range m)).getD a 0 ≤
            ((eqStep edges)^[t] (List.range m)).getD b 0 := by
          rw [Function.iterate_succ_apply']
          exact eqStep_getD_le_neighbor edges _ (hprops.1.symm ▸ hu) hadj.2.2
            (hprops.1.symm ▸ hb)
        exact hstepU.trans hstepB

private theorem exists_short_path_of_eqvGen {m : ℕ} {edges : List (ℕ × ℕ)} {u w : ℕ}
    (hu : u < m) (hw : w < m) (heqv : Relation.EqvGen (EdgeAdj m edges) u w) :
    ∃ path : List ℕ, path.length ≤ m ∧ (∀ x ∈ path, x < m) ∧
      path.head? = some u ∧ path.getLast? = some w ∧
      ∀ i (hi : i + 1 < path.length), EdgeAdj m edges path[i] path[i + 1] := by
  classical
  have hsymm : ∀ x y, EdgeAdj m edges x y → EdgeAdj m edges y x :=
    fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩
  have hrt_all : ∀ a b, Relation.EqvGen (EdgeAdj m edges) a b →
      Relation.ReflTransGen (EdgeAdj m edges) a b := by
    intro a b h
    induction h with
    | rel _ _ hr => exact Relation.ReflTransGen.single hr
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ h' ih =>
      clear h'
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih' => exact Relation.ReflTransGen.head (hsymm _ _ hstep) ih'
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.ReflTransGen.trans ih₁ ih₂
  have hexPath_all : ∀ a b, a < m → b < m → Relation.ReflTransGen (EdgeAdj m edges) a b →
      ∃ path : List ℕ, (∀ x ∈ path, x < m) ∧
        path.head? = some a ∧ path.getLast? = some b ∧
        ∀ i (hi : i + 1 < path.length), EdgeAdj m edges path[i] path[i + 1] := by
    intro a b ha hb hrt
    induction hrt with
    | refl =>
      exact ⟨[a], fun x hx ↦ by simpa [List.mem_singleton.mp hx] using ha, rfl, rfl,
        fun i hi ↦ by simp at hi⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hmem, hhd, hlast, hstep⟩ := ih hbc.1
      refine ⟨p ++ [c], fun x hx ↦ ?_, ?_, by simp, fun i hi ↦ ?_⟩
      · rcases List.mem_append.mp hx with hp | hc
        · exact hmem x hp
        · simpa [List.mem_singleton.mp hc] using hbc.2.1
      · cases p with
        | nil => simp at hhd
        | cons _ _ => simpa using hhd
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < p.length
        · simpa [List.getElem_append_left (Nat.lt_of_succ_lt hlt),
            List.getElem_append_left hlt] using hstep i hlt
        · have hieq : i + 1 = p.length := by omega
          have hi' : i < p.length := by omega
          have hpne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlastElem : p[i] = b := by
            have := List.getLast?_eq_some_getLast hpne
            rw [hlast] at this
            have hgb := Option.some.inj this
            rw [hgb, List.getLast_eq_getElem]
            congr 1
            omega
          simp only [List.getElem_append_left hi', hlastElem]
          have hright : (p ++ [c])[i + 1] = c := by
            rw [List.getElem_append_right (by omega)]
            have : i + 1 - p.length = 0 := by omega
            simp [this]
          simpa [hright] using hbc
  have hexPath := hexPath_all u w hu hw (hrt_all u w heqv)
  let P : ℕ → Prop := fun k ↦ ∃ path : List ℕ, path.length = k ∧ (∀ x ∈ path, x < m) ∧
      path.head? = some u ∧ path.getLast? = some w ∧
      ∀ i (hi : i + 1 < path.length), EdgeAdj m edges path[i] path[i + 1]
  have hexP : ∃ k, P k := by
    obtain ⟨p, h1, h2, h3, h4⟩ := hexPath
    exact ⟨p.length, p, rfl, h1, h2, h3, h4⟩
  obtain ⟨path, hlen, hmem, hhd, hlast, hstep⟩ := Nat.find_spec hexP
  have hcut : ∀ (i j : Fin path.length), i.val < j.val → path[i.val] = path[j.val] → False := by
    intro i j hlt hij
    let p' := path.take i.val ++ path.drop j.val
    have hp'_len : p'.length < path.length := by
      simp only [p', List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left i.isLt.le]
      omega
    have hmem' : ∀ x ∈ p', x < m := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hmem x (List.mem_of_mem_take h1)
      · exact hmem x (List.mem_of_mem_drop h2)
    have hhd' : p'.head? = some u := by
      by_cases hi0 : i.val = 0
      · have h0 : path[0]'(by omega) = u := by
          cases path with
          | nil => simp at hhd
          | cons _ _ => simpa using Option.some.inj hhd
        have hjval : path[j.val] = u := by
          have := hij
          simp only [hi0] at this
          exact this.symm.trans h0
        simp [p', hi0, hjval]
      · have htne : path.take i.val ≠ [] := by
          intro he
          have := congrArg List.length he
          simp only [List.length_take, List.length_nil] at this
          omega
        rw [List.head?_append_of_ne_nil _ htne]
        cases path with
        | nil => simp at hhd
        | cons a tl =>
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          rw [hk, List.take_succ_cons]
          exact hhd
    have hlast' : p'.getLast? = some w := by
      have hdne : path.drop j.val ≠ [] := by
        intro he
        have := congrArg List.length he
        simp only [List.length_drop, List.length_nil] at this
        omega
      rw [List.getLast?_append_of_ne_nil _ hdne, List.getLast?_drop]
      simp [not_le.mpr j.isLt, hlast]
    have hstep' : ∀ r (hr : r + 1 < p'.length), EdgeAdj m edges p'[r] p'[r + 1] := by
      intro r hr
      have htlen : (path.take i.val).length = i.val := List.length_take_of_le i.isLt.le
      by_cases hr1 : r + 1 < i.val
      · have hr0 : r < i.val := by omega
        simp only [p', List.getElem_append_left (htlen.symm ▸ hr0),
          List.getElem_append_left (htlen.symm ▸ hr1), List.getElem_take]
        exact hstep r (by omega)
      · by_cases hr2 : r < i.val
        · have hreq : r + 1 = i.val := by omega
          have h1 : p'[r] = path[r]'(by omega) := by
            simp [p', List.getElem_append_left (htlen.symm ▸ hr2)]
          have h2 : p'[r + 1] = path[j.val] := by
            have hge : (path.take i.val).length ≤ r + 1 := by omega
            change (path.take i.val ++ path.drop j.val)[r + 1] = path[j.val]
            rw [List.getElem_append_right hge, List.getElem_drop]
            congr 1
            omega
          rw [h1, h2, ← hij]
          simpa [hreq] using hstep r (by omega)
        · simp only [p', List.getElem_append_right (by omega : (path.take i.val).length ≤ r),
            List.getElem_append_right (by omega : (path.take i.val).length ≤ r + 1),
            List.getElem_drop, htlen]
          have hadd : j.val + (r + 1 - i.val) = (j.val + (r - i.val)) + 1 := by omega
          have hlt2 : j.val + (r - i.val) + 1 < path.length := by
            simp only [p', List.length_append, htlen, List.length_drop] at hr
            omega
          simpa [hadd] using hstep (j.val + (r - i.val)) hlt2
    exact Nat.find_min hexP (hlen ▸ hp'_len) ⟨p', rfl, hmem', hhd', hlast', hstep'⟩
  have hnodup : path.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hcut i j hlt hij
    · exact hcut j i hlt hij.symm
  have hlenLe : path.length ≤ m := by
    have hsub : path.toFinset ⊆ Finset.range m := fun x hx ↦
      Finset.mem_range.mpr (hmem x (List.mem_toFinset.mp hx))
    have hcard : path.length = path.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    exact hcard.le.trans ((Finset.card_le_card hsub).trans (by simp))
  exact ⟨path, hlenLe, hmem, hhd, hlast, hstep⟩

/-- Properties of the connected-component representative table `eqRepTable m edges`:
length `m`, values `< m`, equivalence in `EdgeAdj m edges`, and monotonicity `≤ u`. -/
theorem eqRepTable_props (m : ℕ) (edges : List (ℕ × ℕ)) :
    (eqRepTable m edges).length = m ∧
    (∀ u < m, (eqRepTable m edges).getD u 0 < m) ∧
    (∀ u < m, Relation.EqvGen (EdgeAdj m edges) u ((eqRepTable m edges).getD u 0)) ∧
    (∀ u < m, (eqRepTable m edges).getD u 0 ≤ u) :=
  eqRepTable_iter_props m edges m

/-- After `m` rounds of minimum-label propagation, two vertices `u, w < m` receive the same
representative iff they lie in the same connected component of `edges`. -/
theorem eqRepTable_getD_eq_iff (m : ℕ) (edges : List (ℕ × ℕ)) {u w : ℕ}
    (hu : u < m) (hw : w < m) :
    (eqRepTable m edges).getD u 0 = (eqRepTable m edges).getD w 0 ↔
      Relation.EqvGen (EdgeAdj m edges) u w := by
  have hprops := eqRepTable_iter_props m edges m
  constructor
  · intro heq
    rw [eqRepTable] at heq
    have h1 := hprops.2.2.1 u hu
    have h2 := hprops.2.2.1 w hw
    rw [heq] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro heqv
    have hle : ∀ a b : ℕ, a < m → b < m → Relation.EqvGen (EdgeAdj m edges) a b →
        (eqRepTable m edges).getD a 0 ≤ (eqRepTable m edges).getD b 0 := by
      intro a b ha hb hab
      have hrb : (eqRepTable m edges).getD b 0 < m := hprops.2.1 b hb
      have hconn : Relation.EqvGen (EdgeAdj m edges) a ((eqRepTable m edges).getD b 0) :=
        Relation.EqvGen.trans _ _ _ hab (hprops.2.2.1 b hb)
      obtain ⟨path, hlen, hmem, hhd, hlast, hstep⟩ :=
        exists_short_path_of_eqvGen ha hrb hconn
      cases path with
      | nil => simp at hhd
      | cons x xs =>
        exact eqRepTable_iter_path m edges m a ((eqRepTable m edges).getD b 0)
          ha hrb (x :: xs) hlen hmem ⟨hhd, hlast, hstep⟩
    exact le_antisymm (hle u w hu hw heqv) (hle w u hw hu (Relation.EqvGen.symm _ _ heqv))

/-- Computing the connected-component representative table `eqRepTable` is polynomial-time. -/
theorem computableInPolyTime_eqRepTable {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {edges : α → List (ℕ × ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x ↦ eqRepTable (m x) (edges x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List ℕ ↦ eqStep p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) (encList encUnary))
      (encList encUnary) := by
    unfold eqStep
    have hrange : ComputableInPolyTime
        (fun p : List (ℕ × ℕ) × List ℕ ↦ List.range p.2.length)
        (encPair (encList (encPair encUnary encUnary)) (encList encUnary))
        (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encUnary).comp (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.mapWithInput hrange ?_
    let Par := (List (ℕ × ℕ) × List ℕ) × ℕ
    let encPar : Par ↪ List Bool :=
      encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encUnary
    have hpar : ComputableInPolyTime (id : Par → Par) encPar encPar :=
      ComputableInPolyTime.id'
    have hlist : ComputableInPolyTime (fun q : Par ↦ q.1.1) encPar
        (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hinit : ComputableInPolyTime (fun q : Par ↦ q.1.2.getD q.2 0) encPar encUnary :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0
    have hinner : ComputableInPolyTime
        (fun z : (Par × ℕ) × (ℕ × ℕ) ↦
          if z.2.1 == z.1.1.2 then
            if decide (z.2.2 < z.1.1.1.2.length) then min z.1.2 (z.1.1.1.2.getD z.2.2 0)
            else z.1.2
          else if z.2.2 == z.1.1.2 then
            if decide (z.2.1 < z.1.1.1.2.length) then min z.1.2 (z.1.1.1.2.getD z.2.1 0)
            else z.1.2
          else z.1.2)
        (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) encUnary := by
      have hbest : ComputableInPolyTime
          (fun z : (Par × ℕ) × (ℕ × ℕ) ↦ z.1.2)
          (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hu : ComputableInPolyTime
          (fun z : (Par × ℕ) × (ℕ × ℕ) ↦ z.1.1.2)
          (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hrep : ComputableInPolyTime
          (fun z : (Par × ℕ) × (ℕ × ℕ) ↦ z.1.1.1.2)
          (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) (encList encUnary) :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hlen : ComputableInPolyTime
          (fun z : (Par × ℕ) × (ℕ × ℕ) ↦ z.1.1.1.2.length)
          (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) encUnary :=
        (ComputableInPolyTime.length_list encUnary).comp hrep
      have he1 : ComputableInPolyTime
          (fun z : (Par × ℕ) × (ℕ × ℕ) ↦ z.2.1)
          (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have he2 : ComputableInPolyTime
          (fun z : (Par × ℕ) × (ℕ × ℕ) ↦ z.2.2)
          (encPair (encPair encPar encUnary) (encPair encUnary encUnary)) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hget2 := ComputableInPolyTime.listGetDWithInput hrep he2 0
      have hget1 := ComputableInPolyTime.listGetDWithInput hrep he1 0
      have hmin2 := ComputableInPolyTime.unary_min.comp (hbest.prod hget2)
      have hmin1 := ComputableInPolyTime.unary_min.comp (hbest.prod hget1)
      have hlt2 := ComputableInPolyTime.unary_lt.comp (he2.prod hlen)
      have hlt1 := ComputableInPolyTime.unary_lt.comp (he1.prod hlen)
      have hc1 := ComputableInPolyTime.unary_beq he1 hu
      have hc2 := ComputableInPolyTime.unary_beq he2 hu
      exact hc1.ite' (hlt2.ite' hmin2 hbest) (hc2.ite' (hlt1.ite' hmin1 hbest) hbest)
    exact ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encPair encUnary encUnary) (encL := encList (encPair encUnary encUnary))
      (encB := encUnary) (encP := encPar)
      (step := fun (q : Par) (best : ℕ) (e : ℕ × ℕ) ↦
        if e.1 == q.2 then
          if decide (e.2 < q.1.2.length) then min best (q.1.2.getD e.2 0) else best
        else if e.2 == q.2 then
          if decide (e.1 < q.1.2.length) then min best (q.1.2.getD e.1 0) else best
        else best)
      hpar hlist hinit hinner (growth := fun _ ↦ 0) (.const 0) (fun q state e _ ↦ by
        simp only [encUnary_apply, List.length_replicate, Nat.add_zero]
        split_ifs
        · exact Nat.min_le_left _ _
        · exact le_rfl
        · exact Nat.min_le_left _ _
        · exact le_rfl
        · exact le_rfl)
  refine (ComputableInPolyTime.iterateWith_spec
    (encPar := encList (encPair encUnary encUnary)) (encState := encList encUnary)
    hedges hm (ComputableInPolyTime.range.comp hm) hstep
    (fun x _ state ↦ state.length = m x ∧ ∀ k < m x, state.getD k 0 < m x)
    (fun x ↦ ⟨by simp, fun k hk ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa using hk)]
      simp only [Function.comp_apply, List.getElem_range]
      exact hk⟩)
    (fun x _ state _ ⟨hlen, hbd⟩ ↦ ⟨by rw [eqStep_length, hlen], fun k hk ↦ by
      have h1 := eqStep_getD_le_init (edges x) state k (hlen.symm ▸ hk)
      exact h1.trans_lt (hbd k hk)⟩)
    (size := fun x ↦ m x * (2 * m x + 1))
    (hm.polyBounded.mul ((PolyBounded.const 2 |>.mul hm.polyBounded).add (.const 1)))
    (fun x _ state _ ⟨hlen, hbd⟩ ↦ by
      have hle := length_encList_le encUnary state (b := m x) fun a ha ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        have hkm : k < m x := hlen ▸ hk
        have := hbd k hkm
        rw [List.getD_eq_getElem _ _ hk] at this
        simpa using this.le
      simpa [hlen] using hle)).1

end EqualityContraction

/-! ### Core retraction and two-element domain dichotomy -/

/-- A constraint language `(arity, sem)` over `D` is a core if every unary polymorphism of it is
bijective. -/
def IsCore {D Rel : Type*} (arity : Rel → ℕ) (sem : Rel → List D → Bool) : Prop :=
  ∀ e : D → D, HasLangPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0)) →
    Function.Bijective e

/-- Characterization of `IsCore`. -/
theorem isCore_iff {D Rel : Type*} {arity : Rel → ℕ} {sem : Rel → List D → Bool} :
    IsCore arity sem ↔
      ∀ e : D → D, HasLangPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0)) →
        Function.Bijective e :=
  Iff.rfl

/-- Every constraint language over a nonempty finite domain `D`
retracts to a core constraint language on a nonempty subset `D' ⊆ D` with the exact same
satisfiable CSP instances. -/
theorem exists_core_retract {D Rel : Type*} [Finite D] [Nonempty D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ (S : Set D) (_ : Nonempty S),
      IsCore arity (fun r (l : List S) ↦ sem r (l.map Subtype.val)) ∧
      ∀ F : CSP Rel ℕ, F.WellFormed arity →
        (F.Satisfiable sem ↔ F.Satisfiable (fun r (l : List S) ↦ sem r (l.map Subtype.val))) := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let Endos : Set (D → D) := {e | HasLangPolymorphism arity sem (fun x : Fin 1 → D ↦ e (x 0))}
  have hidMem : id ∈ Endos :=
    hasLangPolymorphism_iff.mpr fun r ↦ isPolymorphism_projection (0 : Fin 1) _
  let sizes : Set ℕ := (fun e : D → D ↦ (Set.range e).toFinset.card) '' Endos
  have hsizesNE : sizes.Nonempty := ⟨_, id, hidMem, rfl⟩
  obtain ⟨e, heEnd, heCard⟩ := Nat.find_spec (show ∃ k, k ∈ sizes from hsizesNE)
  have hmin : ∀ g ∈ Endos, (Set.range e).toFinset.card ≤ (Set.range g).toFinset.card := by
    intro g hg
    dsimp only at heCard
    rw [heCard]
    exact Nat.find_min' (show ∃ k, k ∈ sizes from hsizesNE) ⟨g, hg, rfl⟩
  let S : Set D := Set.range e
  let d₀ : D := Classical.arbitrary D
  have hSne : Nonempty S := ⟨⟨e d₀, d₀, rfl⟩⟩
  refine ⟨S, hSne, ?_, ?_⟩
  · intro g hg
    let h : D → D := fun x ↦ (g ⟨e x, x, rfl⟩).val
    have hhEnd : h ∈ Endos := by
      rw [Set.mem_ofPred_eq, hasLangPolymorphism_iff]
      intro r a ha
      have haS : ∀ j : Fin 1, (fun i : Fin (arity r) ↦ (⟨e (a j i), a j i, rfl⟩ : S)) ∈
          langRelation arity (fun r (l : List S) ↦ sem r (l.map Subtype.val)) r := by
        intro j
        rw [mem_langRelation_iff]
        have hmap : (List.ofFn fun i ↦ (⟨e (a j i), a j i, rfl⟩ : S)).map Subtype.val =
            List.ofFn fun i ↦ e (a j i) := by
          rw [List.map_ofFn]; rfl
        rw [hmap]
        exact mem_langRelation_iff.mp
          (hasLangPolymorphism_iff.mp heEnd r (fun _ ↦ a j) (fun _ ↦ ha j))
      have hres := mem_langRelation_iff.mp
        (hasLangPolymorphism_iff.mp hg r (fun j i ↦ ⟨e (a j i), a j i, rfl⟩) haS)
      rw [mem_langRelation_iff]
      have hmap : (List.ofFn fun i ↦ g ⟨e (a 0 i), a 0 i, rfl⟩).map Subtype.val =
          List.ofFn fun i ↦ (g ⟨e (a 0 i), a 0 i, rfl⟩).val := by
        rw [List.map_ofFn]; rfl
      simpa [hmap] using hres
    have hsub : (Set.range h).toFinset ⊆ (Set.range e).toFinset := by
      intro y hy
      obtain ⟨x, rfl⟩ := Set.mem_toFinset.mp hy
      exact Set.mem_toFinset.mpr (g ⟨e x, x, rfl⟩).property
    have hcardEq : (Set.range h).toFinset.card = (Set.range e).toFinset.card :=
      le_antisymm (Finset.card_le_card hsub) (hmin h hhEnd)
    have hsetEq : (Set.range h).toFinset = (Set.range e).toFinset :=
      Finset.eq_of_subset_of_card_le hsub hcardEq.ge
    have hsurj : Function.Surjective g := by
      intro ⟨y, hy⟩
      have hyh : y ∈ Set.range h := Set.mem_toFinset.mp (hsetEq ▸ Set.mem_toFinset.mpr hy)
      obtain ⟨x, hx⟩ := hyh
      exact ⟨⟨e x, x, rfl⟩, Subtype.ext hx⟩
    exact ⟨(Finite.injective_iff_surjective (f := g)).mpr hsurj, hsurj⟩
  · intro F hwf
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v ↦ ⟨e (σ v), σ v, rfl⟩, ?_⟩
      rw [CSP.eval, List.all_eq_true]
      intro c hc
      have hlen := hwf c hc
      have hev := (List.all_eq_true.mp hσ) c hc
      have ha : (fun i : Fin (arity c.rel) ↦ σ (c.scope[i.val]'(hlen.symm ▸ i.isLt))) ∈
          langRelation arity sem c.rel := by
        rw [mem_langRelation_iff]
        have hlist : List.ofFn (fun i : Fin (arity c.rel) ↦
            σ (c.scope[i.val]'(hlen.symm ▸ i.isLt))) = c.scope.map σ := by
          refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
        simpa [Constraint.eval, hlist] using hev
      have hres := mem_langRelation_iff.mp
        (hasLangPolymorphism_iff.mp heEnd c.rel
          (fun _ i ↦ σ (c.scope[i.val]'(hlen.symm ▸ i.isLt))) (fun _ ↦ ha))
      have hlist2 : (c.scope.map fun v ↦ (⟨e (σ v), σ v, rfl⟩ : S)).map Subtype.val =
          List.ofFn fun i : Fin (arity c.rel) ↦ e (σ (c.scope[i.val]'(hlen.symm ▸ i.isLt))) := by
        rw [List.map_map]
        refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
      simpa [Constraint.eval, hlist2] using hres
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v ↦ (σ v).val, ?_⟩
      rw [CSP.eval, List.all_eq_true]
      intro c hc
      have hev := (List.all_eq_true.mp hσ) c hc
      simpa [Constraint.eval, List.map_map, Function.comp_def] using hev


/-- Every finite constraint language over a two-element domain `D` has exact-arity CSP either in
native `P` or native `NPComplete`. -/
theorem finCSPSAT_mem_P_or_npComplete_of_card_two {D : Type*} [Fintype D]
    (hcard : Fintype.card D = 2)
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    FinCSPSAT D arity sem ∈ P (encCSP encRel encNat) ∨
      NPComplete (encCSP encRel encNat) (FinCSPSAT D arity sem) := by
  let e : Bool ≃ D := (Fintype.equivOfCardEq (by simp [hcard]))
  let semB : Rel → List Bool → Bool := fun r l ↦ sem r (l.map e)
  have hEq : FinCSPSAT D arity sem = CSPSAT arity semB := by
    ext F
    rw [mem_finCSPSAT_iff]
    simp only [CSPSAT, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨σ, hσ⟩
      refine ⟨e.symm ∘ σ, ?_⟩
      simpa [CSP.eval, Constraint.eval, semB, List.map_map, Function.comp_def] using hσ
    · rintro ⟨σ, hσ⟩
      refine ⟨e ∘ σ, ?_⟩
      simpa [CSP.eval, Constraint.eval, semB, List.map_map, Function.comp_def] using hσ
  rw [hEq]
  exact CSPSAT.mem_P_or_npComplete encRel arity semB


end Cslib.Complexity.FinCSP
