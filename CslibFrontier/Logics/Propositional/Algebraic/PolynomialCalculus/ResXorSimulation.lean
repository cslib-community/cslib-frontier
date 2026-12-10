/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaSize
public import CslibFrontier.Logics.Propositional.Resolution.ResLin
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Semantic `Res(⊕)` and its simulation by semantic `ΣΠΣ`-PC

A line of resolution over parities, `Res(⊕)`, is a *linear clause* over `𝔽₂`: a disjunction of
linear equations, here `Cslib.Logic.PL.ResLin.LinClause V (ZMod 2)`. *Semantic* `Res(⊕)` keeps the
lines and allows every sound inference from at most two earlier lines
[Alekseev et al., Section 2.2][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. A semantic
`Res(⊕)` refutation of a CNF `φ` is therefore a semantic refutation
(`Cslib.Logic.PL.IsSemanticRefutation`) from the satisfying sets of the clauses of `φ` whose lines
are the satisfying sets of linear clauses (`Cslib.Logic.PL.ResLin.IsSemanticXorRefutation`).

Theorem 2.3 of the report translates such a refutation line by line into semantic `ΣΠΣ`-PC over
`𝔽₂`. A linear clause `(ℓ₁ = b₁) ∨ ⋯ ∨ (ℓₜ = bₜ)` becomes the product `∏ (ℓᵢ + bᵢ)` of affine
forms (`Cslib.Logic.PL.ResLin.LinClause.toPiSigma`), which vanishes exactly where the clause holds.
So every line has at most one product term, and the number `S(π')` of distinct non-zero product
terms is at most the number `L` of lines. A clause that is not a tautology has the same satisfying
assignments as a subclause whose linear forms are linearly independent, hence a subclause of at
most `n` equations on `n` variables (`Cslib.Logic.PL.ResLin.LinClause.exists_subset_card_le`).

`main` already has the syntactic system: `Res(lin_R)` (`Cslib.Logic.PL.ResLin.IsProof`) over
`R = ZMod 2` is `Res(⊕)` with syntactic weakening and linear combinations of two lines. Its rules
are sound and have at most two premises, so its refutations are semantic `Res(⊕)` refutations with
the same number of lines (`Cslib.Logic.PL.ResLin.IsProof.isSemanticXorRefutation`).

## Main definitions

* `Cslib.Logic.PL.ResLin.IsSemanticXorRefutation`: semantic `Res(⊕)` refutations of a CNF.
* `Cslib.Logic.PL.ResLin.semanticRules`: the sound rules on linear clauses with at most two
  premises.
* `Cslib.Logic.PL.ResLin.LinEq.toAffineForm`, `Cslib.Logic.PL.ResLin.LinClause.toPiSigma`: the
  translation of equations and linear clauses into affine forms and `ΠΣ` circuits.

## Main results

* `Cslib.Logic.PL.ResLin.IsSemanticXorRefutation.exists_sigmaPiSigma`: Theorem 2.3. A semantic
  `Res(⊕)` refutation of `φ` with `L` lines gives a semantic `ΣΠΣ`-PC refutation of the clause
  polynomials of `φ` with at most `L` distinct non-zero product terms, in which every line is at
  most one product of at most `n` affine forms.
* `Cslib.Logic.PL.ResLin.IsSemanticXorRefutation.isSemanticRefutation_toPiSigma`: the line-by-line
  translation without the reduction to `n` equations.
* `Cslib.Logic.PL.ResLin.LinClause.exists_subset_card_le`: a linear clause that is not a tautology
  agrees with a subclause of at most `n` equations.
* `Cslib.Logic.PL.ResLin.IsProof.isSemanticXorRefutation`,
  `Cslib.Logic.PL.ResLin.RefutableInSize.exists_isSemanticXorRefutation`: syntactic `Res(⊕)`
  refutations are semantic ones with the same number of lines.

## Implementation notes

* The report measures the translated refutation by its `ΣΠΣ`-size, the number of distinct rooted
  subcircuits, and states the bound `O(n L)`. Circuit DAGs are not modelled here; instead
  `exists_sigmaPiSigma` gives the shape that the bound counts: every line is the empty sum `0`
  (for a tautology) or one product of at most `n` affine forms, so it has at most `n + 2` gates
  above the inputs.
* The report writes an axiom line as the clause itself. A line of `IsSemanticXorRefutation` is an
  axiom when it has the same satisfying assignments as a clause of `φ`, and it may also be any
  tautology. Both relaxations only enlarge the set of refutations, and Theorem 2.3 covers them.
* The bridge goes from syntactic to semantic `Res(⊕)` only. The report cites the converse in
  Section 2.2: every semantic `Res(⊕)` derivation of size `S` is simulated by a syntactic one of
  size at most `3 S` [Itsykson, Sokolov][ItsyksonSokolov2020]. That converse is not formalized
  here.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Sections 2.2 and 2.3.
* [D. Itsykson, D. Sokolov, *Resolution over linear equations modulo two*][ItsyksonSokolov2020]
-/

public section

namespace Cslib.Logic.PL.ResLin

open Finset Cslib.BitString Cslib.Logic.PL.SemanticPC

variable {V : Type*}

/-! ### Linear clauses as `ΠΣ` circuits -/

/-- The affine form of a linear equation over `𝔽₂`: the variables with coefficient `1`, and the
constant term. -/
@[expose] def LinEq.toAffineForm (e : LinEq V (ZMod 2)) : AffineForm V :=
  ⟨e.coeff.support, e.const⟩

/-- The affine form of an equation computes the equation's left-hand side. -/
@[simp] theorem LinEq.eval_toAffineForm (e : LinEq V (ZMod 2)) (σ : V → Bool) :
    e.toAffineForm.eval σ = e.eval σ := by
  rw [AffineForm.eval, LinEq.eval, add_comm, Finsupp.sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ZMod.eq_one_of_ne_zero (Finsupp.mem_support_iff.1 hv)]
  cases σ v <;> simp [bitVal]

/-- **The polynomial of a linear clause** [Alekseev et al., proof of Theorem 2.3]: the product of
the affine forms `ℓ + b` of its equations `ℓ = b`. -/
@[expose] noncomputable def LinClause.toPiSigma (C : LinClause V (ZMod 2)) : PiSigma V :=
  C.toList.map LinEq.toAffineForm

/-- The product of a linear clause is the product of its equations' left-hand sides. -/
theorem LinClause.eval_toPiSigma (C : LinClause V (ZMod 2)) (σ : V → Bool) :
    C.toPiSigma.eval σ = ∏ e ∈ C, e.eval σ := by
  simp [LinClause.toPiSigma, PiSigma.eval, List.map_map, Function.comp_def]

/-- The product of a linear clause vanishes exactly where the clause holds. -/
theorem LinClause.eval_toPiSigma_eq_zero_iff (C : LinClause V (ZMod 2)) (σ : V → Bool) :
    C.toPiSigma.eval σ = 0 ↔ C.Holds σ := by
  rw [LinClause.eval_toPiSigma, Finset.prod_eq_zero_iff]
  rfl

/-- A linear clause has one affine form for each of its equations. -/
@[simp] theorem LinClause.length_toPiSigma (C : LinClause V (ZMod 2)) :
    C.toPiSigma.length = #C := by
  simp [LinClause.toPiSigma]

/-! ### Few equations suffice -/

/-- The change of the left-hand side of an equation between two assignments is linear in the
coefficients of the equation. -/
private theorem LinEq.eval_sub_eval (e : LinEq V (ZMod 2)) (σ σ₀ : V → Bool) :
    e.eval σ - e.eval σ₀ = Finsupp.linearCombination (ZMod 2)
      (fun v => bitVal (ZMod 2) (σ v) - bitVal (ZMod 2) (σ₀ v)) e.coeff := by
  rw [Finsupp.linearCombination_apply, LinEq.eval, LinEq.eval, Finsupp.sum, Finsupp.sum,
    Finsupp.sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases σ v <;> cases σ₀ v <;> simp [bitVal]

/-- Two assignments that give each equation of a family the same value give the same value to
every equation whose coefficients lie in the span of the family's coefficients. -/
private theorem LinEq.eval_eq_of_mem_span {S : Set (LinEq V (ZMod 2))} {σ σ₀ : V → Bool}
    (hS : ∀ b ∈ S, b.eval σ = b.eval σ₀) {e : LinEq V (ZMod 2)}
    (he : e.coeff ∈ Submodule.span (ZMod 2) (LinEq.coeff '' S)) : e.eval σ = e.eval σ₀ := by
  have hle : Submodule.span (ZMod 2) (LinEq.coeff '' S) ≤ LinearMap.ker
      (Finsupp.linearCombination (ZMod 2)
        fun v => bitVal (ZMod 2) (σ v) - bitVal (ZMod 2) (σ₀ v)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← LinEq.eval_sub_eval b σ σ₀, hS b hb, sub_self]
  have h := hle he
  rw [LinearMap.mem_ker, ← LinEq.eval_sub_eval e σ σ₀] at h
  exact sub_eq_zero.1 h

/-- **Few equations suffice** [Alekseev et al., proof of Theorem 2.3]. A linear clause over `n`
variables that is not a tautology has a subclause of at most `n` equations with the same
satisfying assignments: one whose linear forms are linearly independent and span those of the
clause. -/
theorem LinClause.exists_subset_card_le [Fintype V] (C : LinClause V (ZMod 2)) {σ₀ : V → Bool}
    (hσ₀ : ¬ C.Holds σ₀) :
    ∃ B ⊆ C, #B ≤ Fintype.card V ∧ ∀ σ, B.Holds σ ↔ C.Holds σ := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod 2) fun e : C => (e : LinEq V (ZMod 2)).coeff
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  set B : LinClause V (ZMod 2) := univ.image fun k => (a k : LinEq V (ZMod 2)) with hB_def
  have hBC : B ⊆ C := by
    intro e he
    obtain ⟨k, -, rfl⟩ := mem_image.1 he
    exact (a k).property
  -- every equation of the clause is `1` at `σ₀`
  have h₀ (e : LinEq V (ZMod 2)) (he : e ∈ C) : e.eval σ₀ = 1 :=
    ZMod.eq_one_of_ne_zero fun h => hσ₀ ⟨e, he, h⟩
  -- the coefficients of the subclause span those of the clause
  have hspanB (e : LinEq V (ZMod 2)) (he : e ∈ C) :
      e.coeff ∈ Submodule.span (ZMod 2) (LinEq.coeff '' (B : Set (LinEq V (ZMod 2)))) := by
    have h₁ : e.coeff ∈ Submodule.span (ZMod 2)
        (Set.range ((fun e : C => (e : LinEq V (ZMod 2)).coeff) ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
    refine Submodule.span_mono ?_ h₁
    rintro _ ⟨k, rfl⟩
    exact ⟨a k, mem_coe.2 (mem_image_of_mem _ (mem_univ k)), rfl⟩
  refine ⟨B, hBC, ?_, fun σ => ⟨fun ⟨e, he, h⟩ => ⟨e, hBC he, h⟩, fun ⟨e, he, h⟩ => ?_⟩⟩
  · refine card_image_le.trans ?_
    rw [card_univ, ← Module.finrank_finsupp_self (R := ZMod 2) (ι := V)]
    exact LinearIndependent.fintype_card_le_finrank hli
  -- if no equation of the subclause held at `σ`, the clause's would all be `1` there
  refine Classical.byContradiction fun hB => ?_
  have hS : ∀ b ∈ (B : Set (LinEq V (ZMod 2))), b.eval σ = b.eval σ₀ := fun b hb => by
    rw [h₀ b (hBC (mem_coe.1 hb))]
    exact ZMod.eq_one_of_ne_zero fun hb' => hB ⟨b, mem_coe.1 hb, hb'⟩
  have hσ := LinEq.eval_eq_of_mem_span hS (hspanB e he)
  rw [h₀ e he] at hσ
  exact one_ne_zero (hσ.symm.trans h)

/-! ### Semantic `Res(⊕)` -/

/-- A **semantic `Res(⊕)` refutation** of a CNF `φ` with `L` lines
[Alekseev et al., Section 2.2][AlekseevGryaznovItsyksonPitassiRobereTzameret2026]: linear clauses
over `𝔽₂` whose sets of satisfying assignments form a semantic refutation from those of the clauses
of `φ`. Every line is a clause of `φ` (up to its satisfying assignments), a tautology, or a
consequence of two earlier lines, and some line is unsatisfiable. -/
@[expose] def IsSemanticXorRefutation (φ : CNF V) {L : ℕ} (C : Fin L → LinClause V (ZMod 2)) :
    Prop :=
  IsSemanticRefutation ((fun c : Clause V => {σ | c.eval σ = true}) '' {c | c ∈ φ})
    fun j => {σ | (C j).Holds σ}

/-- The zero sets of the clause polynomials of `φ` are the satisfying sets of its clauses. -/
private theorem image_zeroSet_toBoolPolys (φ : CNF V) :
    (fun g : (V → Bool) → ZMod 2 => {x | g x = 0}) ''
        (evalCubeHom V (ZMod 2) '' {p | p ∈ φ.toBoolPolys (ZMod 2)}) =
      (fun c : Clause V => {σ | c.eval σ = true}) '' {c | c ∈ φ} := by
  have h : {p | p ∈ φ.toBoolPolys (ZMod 2)} = Clause.toBoolPoly (ZMod 2) '' {c | c ∈ φ} := by
    ext p
    simp [CNF.toBoolPolys]
  rw [h, Set.image_image, Set.image_image]
  refine Set.image_congr fun c _ => Set.ext fun x => ?_
  simp only [Set.mem_ofPred_eq, evalCubeHom_apply, Clause.eval_toBoolPoly]
  cases c.eval x <;> simp

/-- A family of `ΣΠΣ` circuits each with at most one product term has at most as many distinct
non-zero product terms as circuits. -/
private theorem ncard_productTerms_le {L : ℕ} {π : Fin L → SigmaPiSigma V}
    (hπ : ∀ j, (π j).length ≤ 1) : (productTerms π).ncard ≤ L := by
  classical
  have hsub : productTerms π ⊆ Set.range fun j => ((π j).head?.map PiSigma.eval).getD 0 := by
    rintro g ⟨-, j, T, hT, rfl⟩
    refine ⟨j, ?_⟩
    have hj := hπ j
    rcases hπj : π j with _ | ⟨T', _ | ⟨T'', l⟩⟩
    · rw [hπj] at hT
      simp at hT
    · rw [hπj, List.mem_singleton] at hT
      simp [hπj, hT]
    · rw [hπj] at hj
      simp at hj
  refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

/-- **Line-by-line translation into semantic `ΣΠΣ`-PC** [Alekseev et al., proof of Theorem 2.3].
Replacing every line of a semantic `Res(⊕)` refutation of `φ` by the product of its affine forms
gives a semantic `ΣΠΣ`-PC refutation of the clause polynomials of `φ`, with at most one product
term on each line, hence at most `L` distinct non-zero product terms. -/
theorem IsSemanticXorRefutation.isSemanticRefutation_toPiSigma {φ : CNF V} {L : ℕ}
    {C : Fin L → LinClause V (ZMod 2)} (h : IsSemanticXorRefutation φ C) :
    IsSemanticRefutation ((fun g => {x | g x = 0}) ''
        (evalCubeHom V (ZMod 2) '' {p | p ∈ φ.toBoolPolys (ZMod 2)}))
      (fun j => {x | SigmaPiSigma.eval [(C j).toPiSigma] x = 0}) ∧
      (productTerms fun j => ([(C j).toPiSigma] : SigmaPiSigma V)).ncard ≤ L := by
  refine ⟨?_, ncard_productTerms_le fun _ => by simp⟩
  rw [IsSemanticXorRefutation] at h
  rw [image_zeroSet_toBoolPolys]
  convert h using 2 with j
  ext x
  simp [LinClause.eval_toPiSigma_eq_zero_iff]

/-- **Theorem 2.3** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (simulation of
`Res(⊕)`). If a CNF `φ` on `n` variables has a semantic `Res(⊕)` refutation with `L` lines, then
the clause polynomials of `φ` have a semantic `ΣΠΣ`-PC refutation `π` with at most `L` distinct
non-zero product terms, `S(π) ≤ L`, in which every line is the empty sum `0` or a single product
of at most `n` affine forms. The report states the size as `ΣΠΣ`-size `O(n L)`; circuit DAGs are
not modelled, and the shape stated here is what that count rests on (see the module
documentation). -/
theorem IsSemanticXorRefutation.exists_sigmaPiSigma [Fintype V] {φ : CNF V} {L : ℕ}
    {C : Fin L → LinClause V (ZMod 2)} (h : IsSemanticXorRefutation φ C) :
    ∃ π : Fin L → SigmaPiSigma V,
      IsSemanticRefutation ((fun g => {x | g x = 0}) ''
          (evalCubeHom V (ZMod 2) '' {p | p ∈ φ.toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0}) ∧
      (productTerms π).ncard ≤ L ∧
      ∀ j, (π j).length ≤ 1 ∧ ∀ T ∈ π j, T.length ≤ Fintype.card V := by
  -- each line is a tautology, or agrees with a product of at most `n` affine forms
  have hline (j : Fin L) : ∃ T : SigmaPiSigma V,
      {x | T.eval x = 0} = {σ | (C j).Holds σ} ∧ T.length ≤ 1 ∧
        ∀ P ∈ T, P.length ≤ Fintype.card V := by
    by_cases htaut : ∀ σ, (C j).Holds σ
    · exact ⟨[], Set.ext fun σ => by simp [htaut σ], by simp, by simp⟩
    simp only [not_forall] at htaut
    obtain ⟨σ₀, hσ₀⟩ := htaut
    obtain ⟨B, -, hcard, hB⟩ := (C j).exists_subset_card_le hσ₀
    refine ⟨[B.toPiSigma], Set.ext fun σ => ?_, by simp, ?_⟩
    · simp [LinClause.eval_toPiSigma_eq_zero_iff, hB σ]
    · simpa using hcard
  choose π hπ hlen hterm using hline
  refine ⟨π, ?_, ncard_productTerms_le hlen, fun j => ⟨hlen j, hterm j⟩⟩
  rw [IsSemanticXorRefutation] at h
  rw [image_zeroSet_toBoolPolys]
  convert h using 2 with j
  exact hπ j

/-! ### Syntactic `Res(⊕)` refutations are semantic -/

/-- The rules of semantic `Res(⊕)`: every inference on linear clauses over `𝔽₂` from at most two
premises that is sound on Boolean assignments. -/
@[expose] def semanticRules : Set (LineRule (LinClause V (ZMod 2))) :=
  {r | r.premises.length ≤ 2 ∧ ∀ σ, (∀ p ∈ r.premises, p.Holds σ) → r.concl.Holds σ}

/-- A rule of semantic `Res(⊕)` has at most two premises and is sound. -/
theorem mem_semanticRules {r : LineRule (LinClause V (ZMod 2))} :
    r ∈ semanticRules ↔
      r.premises.length ≤ 2 ∧ ∀ σ, (∀ p ∈ r.premises, p.Holds σ) → r.concl.Holds σ :=
  Iff.rfl

/-- Every `Res(⊕)` derivation (`Res(lin_R)` over `ZMod 2`) is a derivation by the rules of semantic
`Res(⊕)` with the same lines: each of its rules has at most two premises and is sound. -/
theorem IsProof.lineProof [DecidableEq V] {Γ : Set (LinClause V (ZMod 2))}
    {ls : List (LinClause V (ZMod 2))} (h : IsProof Γ ls) : LineProof semanticRules Γ ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hC ih => exact ih.hyp hC
  | boolAx v _ ih =>
    exact ih.step (r := ⟨[], boolAxiom v⟩)
      (mem_semanticRules.2 ⟨by simp, fun σ _ => holds_boolAxiom σ v⟩) (by simp)
  | tautZero _ ih =>
    exact ih.step (r := ⟨[], {0}⟩)
      (mem_semanticRules.2 ⟨by simp, fun σ _ => ⟨0, by simp, LinEq.holds_zero σ⟩⟩) (by simp)
  | @linComb ls α β C₁ C₂ e₁ e₂ _ h₁ h₂ ih =>
    refine ih.step (r := ⟨[insert e₁ C₁, insert e₂ C₂], insert (α • e₁ + β • e₂) (C₁ ∪ C₂)⟩)
      (mem_semanticRules.2 ⟨by simp, fun σ hσ => ?_⟩) (by simp [h₁, h₂])
    obtain ⟨f₁, hf₁, hσ₁⟩ := hσ (insert e₁ C₁) (by simp)
    obtain ⟨f₂, hf₂, hσ₂⟩ := hσ (insert e₂ C₂) (by simp)
    rcases mem_insert.1 hf₁ with rfl | hf₁
    · rcases mem_insert.1 hf₂ with rfl | hf₂
      · refine ⟨_, mem_insert_self _ _, ?_⟩
        simp only [LinEq.Holds] at hσ₁ hσ₂ ⊢
        rw [LinEq.eval_add, LinEq.eval_smul, LinEq.eval_smul, hσ₁, hσ₂, mul_zero, mul_zero,
          add_zero]
      · exact ⟨f₂, mem_insert_of_mem (mem_union_right _ hf₂), hσ₂⟩
    · exact ⟨f₁, mem_insert_of_mem (mem_union_left _ hf₁), hσ₁⟩
  | @simplify ls C c hc _ hmem ih =>
    refine ih.step (r := ⟨[insert (LinEq.ofConst c) C], C⟩)
      (mem_semanticRules.2 ⟨by simp, fun σ hσ => ?_⟩) (by simp [hmem])
    obtain ⟨f, hf, hσf⟩ := hσ (insert (LinEq.ofConst c) C) (by simp)
    rcases mem_insert.1 hf with rfl | hf
    · exact (hc (by simpa [LinEq.Holds] using hσf)).elim
    · exact ⟨f, hf, hσf⟩
  | @weaken ls C D _ hmem hsub ih =>
    refine ih.step (r := ⟨[C], D⟩) (mem_semanticRules.2 ⟨by simp, fun σ hσ => ?_⟩)
      (by simp [hmem])
    obtain ⟨f, hf, hσf⟩ := hσ C (by simp)
    exact ⟨f, hsub hf, hσf⟩
  | @scaleContract ls C e γ hγ _ hmem ih =>
    refine ih.step (r := ⟨[insert (γ • e) C], insert e C⟩)
      (mem_semanticRules.2 ⟨by simp, fun σ hσ => ?_⟩) (by simp [hmem])
    obtain ⟨f, hf, hσf⟩ := hσ (insert (γ • e) C) (by simp)
    rcases mem_insert.1 hf with rfl | hf
    · rw [LinEq.Holds, LinEq.eval_smul] at hσf
      exact ⟨e, mem_insert_self _ _, hγ _ hσf⟩
    · exact ⟨f, mem_insert_of_mem hf, hσf⟩

/-- **Syntactic `Res(⊕)` refutations are semantic ones.** A `Res(⊕)` refutation of `φ` (a
`Res(lin_R)` refutation over `ZMod 2` from the clauses of `φ`), read from its first line, is a
semantic `Res(⊕)` refutation of `φ` with the same number of lines. -/
theorem IsProof.isSemanticXorRefutation [DecidableEq V] {φ : CNF V}
    {ls : List (LinClause V (ZMod 2))} (h : IsProof (cnfToLinClauses φ) ls)
    (hbot : (∅ : LinClause V (ZMod 2)) ∈ ls) :
    IsSemanticXorRefutation φ fun j : Fin ls.reverse.length => ls.reverse[j] :=
  h.lineProof.toSemanticRefutation
    (init := (fun c : Clause V => {σ | c.eval σ = true}) '' {c | c ∈ φ})
    (models := fun C => {σ | C.Holds σ})
    (fun _ ⟨c, hc, hC⟩ => ⟨c, hc, by
      subst hC
      exact Set.ext fun σ => (holds_clauseToLinClause_iff σ c).symm⟩)
    (fun _ hr => (mem_semanticRules.1 hr).1) (fun _ hr σ hp => (mem_semanticRules.1 hr).2 σ hp)
    hbot fun _ ⟨_, he, _⟩ => by simp at he

/-- A `Res(⊕)` refutation of `φ` in at most `s` lines gives a semantic `Res(⊕)` refutation of `φ`
with at most `s` lines. -/
theorem RefutableInSize.exists_isSemanticXorRefutation [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : RefutableInSize (cnfToLinClauses (R := ZMod 2) φ) s) :
    ∃ L ≤ s, ∃ C : Fin L → LinClause V (ZMod 2), IsSemanticXorRefutation φ C := by
  obtain ⟨ls, hls, hbot, hlen⟩ := h
  exact ⟨ls.reverse.length, by simpa using hlen, _, hls.isSemanticXorRefutation hbot⟩

end Cslib.Logic.PL.ResLin
