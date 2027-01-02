/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Diophantine.Basic
public import CslibFrontier.Computability.WordEquations.Gadgets
public import Mathlib.Computability.Reduce

import CslibFrontier.Foundations.Data.Int.Primrec

/-!
# Word equations with linear length constraints are undecidable

This is Theorems 1.1 and 1.2 of [AnthropicCryptoNotes2026WordEquations]. Fix one gadget `M`
that defines multiplication (`definable_product`). From a polynomial `p` with integer coefficients
the reduction introduces an unknown for each product that is formed in evaluating the monomials of
`p`, with a copy of `M` for each, so that `p = 0` becomes a linear equation; a monomial is the list
of its factors, and the products in question are the suffixes of these lists. The gadget for the
polynomial is then turned into one strictly regular constrained equation (`reduction`).

**Theorem 1.2** (`exists_reduction`): over any alphabet with at least two letters, a computable
function takes each polynomial `p` to a single strictly regular word equation with length
constraints whose solutions have, as the lengths of the variables `X₀, X₂, X₄, …`, exactly the
zeros of `p` in natural numbers. So Hilbert's tenth problem many-one reduces to the satisfiability
of word equations with linear length constraints (`hasNatZero_manyOneReducible_satisfiable`).

**Theorem 1.1** follows with the undecidability of Hilbert's tenth problem, the theorem of
Davis, Putnam, Robinson and Matiyasevich, which is not formalized here. It is stated as the step
`not_decidableOnRegular_of_not_computablePred_hasNatZero`, with that theorem as its hypothesis.

As [AnthropicCryptoNotes2026WordEquations, §1] reports, Li [Li2026StrictRegularWordEquations] and
Gambhir prove undecidability independently, by related routes; their proofs are not followed here.

## Main definitions

* `Cslib.WordEquations.reduction`: the reduction from a polynomial to a constrained equation,
  built on a multiplication gadget.
* `Cslib.WordEquations.DecidableOnRegular`: some partial recursive function decides the
  satisfiability of every regular constrained equation.

## Main results

* `Cslib.WordEquations.reduction_correct`: the reduction is correct.
* `Cslib.WordEquations.primrec_reduction`: the reduction is primitive recursive.
* `Cslib.WordEquations.exists_reduction`: Theorem 1.2.
* `Cslib.WordEquations.hasNatZero_manyOneReducible_satisfiable`: Hilbert's tenth problem many-one
  reduces to the satisfiability of constrained equations, over any two letters.
* `Cslib.WordEquations.not_decidableOnRegular_of_not_computablePred_hasNatZero`: Theorem 1.1,
  assuming the undecidability of Hilbert's tenth problem.

## References

* [Anthropic, *Word equations with length constraints are undecidable*, note 000192 of
  crypto-notes][AnthropicCryptoNotes2026WordEquations], Theorems 1.1 and 1.2
* [Y. V. Matiyasevich, *Hilbert's Tenth Problem*][Matiyasevich1993]
* [Q. Li, *Undecidability of strict-regular word equations with linear length
  constraints*][Li2026StrictRegularWordEquations]
-/

public section

namespace Cslib.WordEquations

open Combinatorics.Words (WordEquation)
open Combinatorics.Words.WordEquation
open Diophantine (IntPolynomial)

variable {α : Type} {M : Gadget α (Fin 3)}

/-! ### Polynomials as linear forms in their monomials -/

/-- The value of a monomial, given as the list of its factors. -/
@[expose] def monomialValue (ξ : ℕ → ℕ) (l : List ℕ) : ℕ := (l.map ξ).prod

/-- A polynomial as a linear form in its monomials. -/
@[expose] def formInMonomials (p : IntPolynomial) : AffineForm (List ℕ) := ⟨p.terms, 0⟩

theorem eval_formInMonomials (p : IntPolynomial) (ξ : ℕ → ℕ) :
    (formInMonomials p).eval (monomialValue ξ) = p.eval ξ := by
  simp [formInMonomials, AffineForm.eval, IntPolynomial.eval, monomialValue]

/-! ### The reduction -/

/-- Ties the unknown of a monomial (`inr l`) to that of the monomial with one factor less, by a
copy of the multiplication gadget `M`. -/
@[expose] def monomialGadget (M : Gadget α (Fin 3)) : List ℕ → Gadget α (ℕ ⊕ List ℕ)
  | [] => .linear ⟨[(1, .inr [])], -1⟩
  | i :: l => M.on ![.inl i, .inr l, .inr (i :: l)]

/-- The linear equation `F = 0` in the monomials, with the gadgets for all suffixes of its
monomials. -/
@[expose] def polynomialGadget (M : Gadget α (Fin 3)) (F : AffineForm (List ℕ)) : Gadget α ℕ :=
  ((Gadget.all (F.terms.flatMap fun t => t.2.tails) (monomialGadget M)).and
    (.linear (F.rename .inr))).project

/-- **The reduction** from a polynomial to one constrained equation, given a gadget `M` for
multiplication. The unknown `xᵢ` of the polynomial is the length of the variable `X₂ᵢ`. -/
@[expose] def reduction (M : Gadget α (Fin 3)) (p : IntPolynomial) : ConstrainedEquation α :=
  (polynomialGadget M (formInMonomials p)).toEquation.pad

/-! ### The reduction is correct -/

/-- The numbers `η` follow, at one monomial, the recursion by which monomials are evaluated. -/
private def FollowsRecursion (ξ : ℕ → ℕ) (η : List ℕ → ℕ) : List ℕ → Prop
  | [] => η [] = 1
  | i :: l => η (i :: l) = ξ i * η l

private theorem eq_monomialValue {ξ : ℕ → ℕ} {η : List ℕ → ℕ} {l : List ℕ}
    (h : ∀ s ∈ l.tails, FollowsRecursion ξ η s) : η l = monomialValue ξ l := by
  induction l with
  | nil => exact h [] (by simp)
  | cons i l ih =>
    rw [List.tails_cons, List.forall_mem_cons] at h
    exact h.1.trans (congrArg _ (ih h.2))

private theorem defines_monomialGadget (hM : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1) :
    ∀ l : List ℕ, (monomialGadget M l).Defines
      fun ζ => FollowsRecursion (fun i => ζ (.inl i)) (fun s => ζ (.inr s)) l
  | [] => (Gadget.defines_linear _).congr fun _ => by simp [FollowsRecursion]; omega
  | _ :: _ => hM.on _

private theorem defines_polynomialGadget [Nonempty α] (hM : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1)
    (F : AffineForm (List ℕ)) :
    (polynomialGadget M F).Defines fun ξ => F.eval (monomialValue ξ) = 0 := by
  have products :=
    Gadget.Defines.all (F.terms.flatMap fun t => t.2.tails) (defines_monomialGadget hM)
  refine (products.and (Gadget.defines_linear _)).project.congr fun ξ => ?_
  simp only [List.forall_mem_flatMap, AffineForm.eval_rename, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨η, recursion, zero⟩
    rwa [AffineForm.eval_congr fun t ht => eq_monomialValue (recursion t ht)] at zero
  · exact fun zero => ⟨monomialValue ξ, fun _ _ s _ => by cases s <;> rfl, zero⟩

/-- The reduction is correct: its value is strictly regular, and the lengths of the variables
`X₂ᵢ` in its solutions range over exactly the zeros of `p`. -/
theorem reduction_correct [Nonempty α] (hM : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1)
    (p : IntPolynomial) : (reduction M p).IsStrictlyRegular ∧ ∀ x : ℕ → ℕ,
      (∃ σ, (reduction M p).IsSolution σ ∧ ∀ i, (σ (2 * i)).length = x i) ↔ p.eval x = 0 := by
  have h := defines_polynomialGadget hM (formInMonomials p)
  simp only [eval_formInMonomials] at h
  simp only [reduction, ConstrainedEquation.isSolution_pad]
  exact ⟨ConstrainedEquation.isStrictlyRegular_pad h.isStrictlyRegular_toEquation,
    h.lengths_toEquation⟩

/-- On the polynomial `x₀² − 4`, whose one monomial repeats the unknown `x₀`, the variable `X₀` of
the reduction can have length `2` but not length `3`. -/
private example [Nonempty α] (hM : M.Defines fun ξ => ξ 2 = ξ 0 * ξ 1) :
    (∃ σ, (reduction M ⟨[(1, [0, 0]), (-4, [])]⟩).IsSolution σ ∧ (σ 0).length = 2) ∧
      ¬∃ σ, (reduction M ⟨[(1, [0, 0]), (-4, [])]⟩).IsSolution σ ∧ (σ 0).length = 3 := by
  have lengths := (reduction_correct hM ⟨[(1, [0, 0]), (-4, [])]⟩).2
  refine ⟨?_, fun ⟨σ, hσ, h⟩ => ?_⟩
  · obtain ⟨σ, hσ, h⟩ := (lengths fun _ => 2).2 (by simp [IntPolynomial.eval])
    exact ⟨σ, hσ, h 0⟩
  · have := (lengths fun i => (σ (2 * i)).length).1 ⟨σ, hσ, fun _ => rfl⟩
    simp [IntPolynomial.eval, h] at this

/-! ### The reduction is computable -/

/-- Gadgets as pairs of their equations and their constraints. -/
def Gadget.equivProd (α ι : Type) :
    Gadget α ι ≃ List (WordEquation (α ⊕ ℕ)) × List (AffineForm (ι ⊕ ℕ)) where
  toFun G := (G.equations, G.constraints)
  invFun p := ⟨p.1, p.2⟩

instance {ι : Type} [Primcodable α] [Primcodable ι] : Primcodable (Gadget α ι) :=
  Primcodable.ofEquiv _ (Gadget.equivProd α ι)

section Computable

open Primrec

variable [Primcodable α] {β ι κ : Type} [Primcodable β] [Primcodable ι] [Primcodable κ]

private theorem primrec_equations :
    Primrec (Gadget.equations : Gadget α ι → List (WordEquation (α ⊕ ℕ))) :=
  fst.comp (of_equiv (e := Gadget.equivProd α ι))

private theorem primrec_constraints :
    Primrec (Gadget.constraints : Gadget α ι → List (AffineForm (ι ⊕ ℕ))) :=
  snd.comp (of_equiv (e := Gadget.equivProd α ι))

private theorem primrec₂_gadget : Primrec₂ (Gadget.mk :
    List (WordEquation (α ⊕ ℕ)) → List (AffineForm (ι ⊕ ℕ)) → Gadget α ι) :=
  (of_equiv_symm (e := Gadget.equivProd α ι)).comp₂ Primrec₂.pair

/-- `Sum.elim` of two primitive recursive functions of a parameter. -/
private theorem primrec₂_sumElim {γ δ σ : Type} [Primcodable γ] [Primcodable δ] [Primcodable σ]
    {f : β → γ → σ} {g : β → δ → σ} (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ fun b => Sum.elim (f b) (g b) :=
  (sumCasesOn snd (hf.comp (fst.comp fst) snd).to₂ (hg.comp (fst.comp fst) snd).to₂).of_eq
    fun ⟨_, s⟩ => by cases s <;> rfl

private theorem primrec_renameVars {ρ : β → ℕ → ℕ} {E : β → Pattern α} (hρ : Primrec₂ ρ)
    (hE : Primrec E) : Primrec fun b => renameVars (ρ b) (E b) :=
  list_map hE (primrec₂_sumElim (sumInl.comp snd).to₂ (sumInr.comp hρ).to₂)

private theorem primrec_rename {ρ : β → ℕ → ℕ} {E : β → WordEquation (α ⊕ ℕ)}
    (hρ : Primrec₂ ρ) (hE : Primrec E) : Primrec fun b => (E b).rename (ρ b) :=
  WordEquation.primrec₂_mk.comp (primrec_renameVars hρ (WordEquation.primrec_lhs.comp hE))
    (primrec_renameVars hρ (WordEquation.primrec_rhs.comp hE))

private theorem primrec_formRename {φ : β → ι → κ} {f : β → AffineForm ι} (hφ : Primrec₂ φ)
    (hf : Primrec f) : Primrec fun b => (f b).rename (φ b) :=
  AffineForm.primrec₂_mk.comp
    (list_map (AffineForm.primrec_terms.comp hf)
      (pair (fst.comp snd) (hφ.comp fst (snd.comp snd))).to₂)
    (AffineForm.primrec_const.comp hf)

private theorem primrec_formSub {f g : β → AffineForm ι} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun b => (f b).sub (g b) :=
  AffineForm.primrec₂_mk.comp
    (list_append.comp (AffineForm.primrec_terms.comp hf)
      (list_map (AffineForm.primrec_terms.comp hg)
        (pair (ForMathlib.Primrec.int_neg.comp (fst.comp snd)) (snd.comp snd)).to₂))
    (ForMathlib.Primrec.int_sub.comp (AffineForm.primrec_const.comp hf)
      (AffineForm.primrec_const.comp hg))

private theorem primrec_occurrences : Primrec (occurrences : Pattern α → List ℕ) :=
  listFilterMap .id
    ((sumCasesOn snd (const none).to₂ (option_some.comp snd).to₂).of_eq fun ⟨_, s⟩ => by
      cases s <;> rfl)

private theorem primrec_lengthForm : Primrec (lengthForm : Pattern α → AffineForm ℕ) :=
  AffineForm.primrec₂_mk.comp (list_map primrec_occurrences (pair (const 1) snd).to₂)
    (ForMathlib.Primrec.int_sub.comp (ForMathlib.Primrec.int_natCast.comp list_length)
      (ForMathlib.Primrec.int_natCast.comp (list_length.comp primrec_occurrences)))

private theorem primrec_concat {s : β → List (WordEquation (α ⊕ ℕ))} (hs : Primrec s) :
    Primrec fun b => concat (s b) :=
  WordEquation.primrec₂_mk.comp (list_flatMap hs (WordEquation.primrec_lhs.comp snd).to₂)
    (list_flatMap hs (WordEquation.primrec_rhs.comp snd).to₂)

private theorem primrec_copy {G : β → Gadget α ι} {φ : β → ι → κ ⊕ ℕ} {ρ : β → ℕ → ℕ}
    (hG : Primrec G) (hφ : Primrec₂ φ) (hρ : Primrec₂ ρ) :
    Primrec fun b => (G b).copy (φ b) (ρ b) :=
  primrec₂_gadget.comp
    (list_map (primrec_equations.comp hG)
      (primrec_rename (hρ.comp (fst.comp fst) snd).to₂ snd).to₂)
    (list_map (primrec_constraints.comp hG)
      (primrec_formRename (primrec₂_sumElim (hφ.comp (fst.comp fst) snd).to₂
        (sumInr.comp (hρ.comp (fst.comp fst) snd)).to₂) snd).to₂)

private theorem primrec_and {G G' : β → Gadget α ι} (hG : Primrec G) (hG' : Primrec G') :
    Primrec fun b => (G b).and (G' b) := by
  have even := primrec_copy (κ := ι) hG (sumInl.comp snd).to₂ (nat_mul.comp (const 2) snd).to₂
  have odd := primrec_copy (κ := ι) hG' (sumInl.comp snd).to₂
    (succ.comp (nat_mul.comp (const 2) snd)).to₂
  exact primrec₂_gadget.comp
    (list_append.comp (primrec_equations.comp even) (primrec_equations.comp odd))
    (list_append.comp (primrec_constraints.comp even) (primrec_constraints.comp odd))

private theorem primrec_linear {f : β → AffineForm ι} (hf : Primrec f) :
    Primrec fun b => (Gadget.linear (f b) : Gadget α ι) :=
  primrec₂_gadget.comp (const [])
    (list_cons.comp (primrec_formRename (sumInl.comp snd).to₂ hf) (const []))

private theorem primrec_all {l : β → List κ} {G : β → κ → Gadget α ι} (hl : Primrec l)
    (hG : Primrec₂ G) : Primrec fun b => Gadget.all (l b) (G b) :=
  (list_foldr hl (const (⟨[], []⟩ : Gadget α ι))
    (primrec_and (hG.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun _ => rfl

private theorem primrec_project {G : β → Gadget α (ι ⊕ κ)} (hG : Primrec G) :
    Primrec fun b => (G b).project :=
  primrec_copy hG (primrec₂_sumElim (sumInl.comp snd).to₂
    (sumInr.comp (nat_mul.comp (const 2) (Primrec.encode.comp snd))).to₂)
    (succ.comp (nat_mul.comp (const 2) snd)).to₂

private theorem primrec_tails : Primrec (List.tails : List ℕ → List (List ℕ)) :=
  (list_rec .id (const [[]])
    (list_cons.comp (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
      (snd.comp (snd.comp snd))).to₂).of_eq fun l => by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.tails_cons, ← ih]; rfl

private theorem primrec_monomialGadget (M : Gadget α (Fin 3)) : Primrec (monomialGadget M) := by
  have args : Primrec₂ fun (q : ℕ × List ℕ) (j : Fin 3) =>
      (![Sum.inl q.1, Sum.inr q.2, Sum.inr (q.1 :: q.2)] : Fin 3 → ℕ ⊕ List ℕ) j :=
    (list_getD (.inl 0)).comp₂
      (list_cons.comp (sumInl.comp (fst.comp fst)) (list_cons.comp (sumInr.comp (snd.comp fst))
        (list_cons.comp (sumInr.comp (list_cons.comp (fst.comp fst) (snd.comp fst)))
          (const [])))).to₂
      (fin_val.comp snd).to₂ |>.of_eq fun q j => by fin_cases j <;> rfl
  have on : Primrec fun q : ℕ × List ℕ =>
      M.on ![Sum.inl q.1, Sum.inr q.2, Sum.inr (q.1 :: q.2)] :=
    (primrec_copy (const M) (sumInl.comp args).to₂ Primrec₂.right).of_eq fun _ => rfl
  exact (list_casesOn .id (primrec_linear (const _)) (on.comp snd).to₂).of_eq fun l => by
    cases l <;> rfl

private theorem primrec_polynomialGadget (M : Gadget α (Fin 3)) :
    Primrec (polynomialGadget M) :=
  primrec_project (primrec_and
    (primrec_all (list_flatMap AffineForm.primrec_terms (primrec_tails.comp (snd.comp snd)).to₂)
      ((primrec_monomialGadget M).comp snd).to₂)
    (primrec_linear (primrec_formRename (sumInr.comp snd).to₂ .id)))

private theorem primrec_toEquation : Primrec (Gadget.toEquation : Gadget α ℕ → _) := by
  have system := list_map (primrec_equations (α := α) (ι := ℕ))
    (primrec_rename (succ.comp (nat_mul.comp (const 2) snd)).to₂ snd).to₂
  exact (ConstrainedEquation.primrec₂_mk (α := α)).comp (primrec_concat system)
    (list_append.comp
      (list_map system
        (primrec_formSub (primrec_lengthForm.comp (WordEquation.primrec_lhs.comp snd))
          (primrec_lengthForm.comp (WordEquation.primrec_rhs.comp snd))).to₂)
      (list_map primrec_constraints (primrec_formRename (primrec₂_sumElim
        (nat_mul.comp (const 2) snd).to₂ (succ.comp (nat_mul.comp (const 2) snd)).to₂) snd).to₂))

private theorem primrec_pad : Primrec (ConstrainedEquation.pad : ConstrainedEquation α → _) := by
  have mentioned := list_flatMap (ConstrainedEquation.primrec_constraints (α := α))
    (list_map (AffineForm.primrec_terms.comp snd) (snd.comp snd).to₂).to₂
  have vars : Primrec fun I : ConstrainedEquation α => I.equation.vars :=
    list_append.comp (primrec_occurrences.comp (WordEquation.primrec_lhs.comp
      ConstrainedEquation.primrec_equation))
      (primrec_occurrences.comp (WordEquation.primrec_rhs.comp
        ConstrainedEquation.primrec_equation))
  have test : Primrec₂ fun (I : ConstrainedEquation α) (n : ℕ) =>
      (I.constraints.flatMap fun f => f.terms.map fun t => t.2).any (· == n) &&
        !(I.equation.vars.any (· == n)) :=
    Primrec.and.comp (list_any (mentioned.comp fst) (Primrec.beq.comp snd (snd.comp fst)).to₂)
      (Primrec.not.comp (list_any (vars.comp fst) (Primrec.beq.comp snd (snd.comp fst)).to₂))
  have new := listFilterMap (list_range.comp (succ.comp (list_sum mentioned)))
    (Primrec.cond test (option_some.comp snd) (const none)).to₂
  refine (ConstrainedEquation.primrec₂_mk.comp (WordEquation.primrec₂_mk.comp
    (list_append.comp (list_map new (sumInr.comp snd).to₂)
      (WordEquation.primrec_lhs.comp ConstrainedEquation.primrec_equation))
    (list_append.comp (list_map new (sumInr.comp snd).to₂)
      (WordEquation.primrec_rhs.comp ConstrainedEquation.primrec_equation)))
    ConstrainedEquation.primrec_constraints).of_eq fun I => ?_
  have filter (l : List ℕ) (q : ℕ → Bool) :
      l.filterMap (fun n => bif q n then some n else none) = l.filter q := by
    induction l with
    | nil => rfl
    | cons n l ih => cases h : q n <;> simp_all
  simp only [ConstrainedEquation.pad, filter]
  congr 4 <;> exact List.filter_congr fun n _ => by
    rw [Bool.eq_iff_iff]
    simpa using fun _ _ _ _ => ⟨fun h hn => h n hn rfl, fun h _ hx e => h (e ▸ hx)⟩

/-- The reduction is primitive recursive, for every choice of the gadget `M`. -/
theorem primrec_reduction (M : Gadget α (Fin 3)) : Primrec (reduction M) :=
  primrec_pad.comp (primrec_toEquation.comp ((primrec_polynomialGadget M).comp
    (AffineForm.primrec₂_mk.comp Diophantine.IntPolynomial.primrec_terms (const 0))))

end Computable

/-! ### The theorems -/

/-- **Theorem 1.2** of [AnthropicCryptoNotes2026WordEquations]. Over any alphabet with at least
two letters, a computable function takes each polynomial `p` with integer coefficients to a
strictly regular word equation with length constraints such that the lengths of the variables
`X₀, X₂, X₄, …` in its solutions range over exactly the zeros of `p` in natural numbers: the
unknown `xᵢ` is the length `|X₂ᵢ|`. -/
theorem exists_reduction (α : Type) [Nontrivial α] [Primcodable α] :
    ∃ reduce : IntPolynomial → ConstrainedEquation α, Computable reduce ∧ ∀ p : IntPolynomial,
      (reduce p).IsStrictlyRegular ∧ ∀ x : ℕ → ℕ,
        (∃ σ, (reduce p).IsSolution σ ∧ ∀ i, (σ (2 * i)).length = x i) ↔ p.eval x = 0 := by
  obtain ⟨M, multiplies⟩ := definable_product α
  exact ⟨reduction M, (primrec_reduction M).to_comp, reduction_correct multiplies⟩

/-- Hilbert's tenth problem many-one reduces to the satisfiability of word equations with linear
length constraints over any alphabet with at least two letters, through instances whose equation
is strictly regular. -/
theorem hasNatZero_manyOneReducible_satisfiable (α : Type) [Nontrivial α] [Primcodable α] :
    IntPolynomial.HasNatZero ≤₀ fun I : ConstrainedEquation α =>
      I.IsStrictlyRegular ∧ ∃ σ, I.IsSolution σ := by
  obtain ⟨reduce, computable, correct⟩ := exists_reduction α
  refine ⟨reduce, computable, fun p => ?_⟩
  simp only [IntPolynomial.HasNatZero, (correct p).1, true_and]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ, -⟩ := ((correct p).2 x).2 hx
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, ((correct p).2 _).1 ⟨σ, hσ, fun _ => rfl⟩⟩

/-- Some partial recursive function decides, for every constrained equation whose word equation is
regular, whether it has a solution. Outside the regular equations it may answer anything, or
nothing. -/
@[expose] def DecidableOnRegular (α : Type) [Primcodable α] : Prop :=
  ∃ f : ConstrainedEquation α →. Bool, Partrec f ∧ ∀ I : ConstrainedEquation α,
    I.equation.IsRegular → ∃ b ∈ f I, (b = true ↔ ∃ σ, I.IsSolution σ)

/-- **Theorem 1.1** of [AnthropicCryptoNotes2026WordEquations], as a step: it falls short of the
source by assuming the undecidability of Hilbert's tenth problem (the theorem of Davis, Putnam,
Robinson and Matiyasevich), which the source proves and which is not formalized here. Over any
alphabet with at least two letters, no algorithm decides whether a regular word equation has a
solution that satisfies given linear length constraints. -/
theorem not_decidableOnRegular_of_not_computablePred_hasNatZero
    (h10 : ¬ComputablePred IntPolynomial.HasNatZero) (α : Type) [Nontrivial α] [Primcodable α] :
    ¬DecidableOnRegular α := by
  rintro ⟨f, hf, decides⟩
  obtain ⟨reduce, computable, correct⟩ := exists_reduction α
  have total (p : IntPolynomial) : ∃ b ∈ f (reduce p), (b = true ↔ p.HasNatZero) := by
    obtain ⟨b, hb, iff⟩ := decides (reduce p) (correct p).1.1.isRegular
    refine ⟨b, hb, iff.trans ⟨fun ⟨σ, hσ⟩ => ⟨_, ((correct p).2 _).1 ⟨σ, hσ, fun _ => rfl⟩⟩,
      fun ⟨x, hx⟩ => ?_⟩⟩
    obtain ⟨σ, hσ, -⟩ := ((correct p).2 x).2 hx
    exact ⟨σ, hσ⟩
  choose b hb iff using total
  have : Computable b := by
    refine Partrec.of_eq (hf.comp computable) fun p => ?_
    exact Part.eq_some_iff.2 (hb p)
  classical
  exact h10 ⟨inferInstance, this.of_eq fun p => by
    cases h : b p <;> simp [← iff p, h]⟩

end Cslib.WordEquations
