/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Relation.Confluence
public import CslibFrontier.Init

/-!
# Hindley Sharpness, Church–Rosser Confluence, SKI Combinators, and Tait Strong Normalization

Strictly computable (zero `noncomputable` declarations), zero-`Real`, and zero-`Complex`
formalization of four cornerstones of abstract rewriting, untyped and typed lambda calculus, and
combinatory logic, built directly over `Cslib.Foundations.Relation.Confluence` (`Relation.Diamond`,
`Relation.LocallyConfluent`, `Relation.Confluent`, `Relation.ChurchRosser`, `Relation.Normal`,
`Relation.Terminating`, and Newman's lemma `Relation.LocallyConfluent.terminating_toConfluent`):

1. **Diamond-sandwich confluence and J. R. Hindley's sharpness counterexample:** diamond sandwich
   confluence (`confluent_of_diamond_sandwich`) over `Relation.Diamond` and `Relation.Confluent`,
   and Hindley's four-element non-terminating locally confluent yet non-confluent counterexample
   showing termination cannot be dropped from Newman's (1942) lemma.
2. **Untyped de Bruijn lambda calculus and A. Church and J. B. Rosser's (1936) confluence
   theorem:** computable de Bruijn terms (`LamTerm`), shifting (`lamShift`), capture-avoiding
   substitution (`lamSubst`) with exact shift, cancellation, closedness, and general
   substitution-composition laws, single-step `β`-reduction (`BetaStep`), parallel reduction
   (`ParBeta`), M. Takahashi's (1995) computable complete development (`takahashiComplete`)
   satisfying the exact triangle property, full `β`-confluence and normal-form uniqueness,
   equational consistency (`¬ BetaConv lamTrue lamFalse`), H. B. Curry's `curryY` and A. M.
   Turing's (1937) `turingTheta` fixed-point combinators, and non-normalization of `lamOmega`,
   `curryY`, and `turingTheta`.
3. **M. Schönfinkel's (1924) and H. B. Curry's (1958) `SKI` combinatory completeness:** computable
   `SKITerm`, weak reduction (`SKIWeakStep`), parallel weak reduction (`SKIParWeak`) with
   Takahashi complete development (`skiTakahashi`), confluence and consistency of weak reduction,
   derivability of `I` as `S K K` (`skiDerivedI`) with computable `{S, K}` projection
   (`skiElimI`), computable de Bruijn bracket abstraction (`skiAbstract`), and two-way
   translations `lamToSKI` and `skiToLam` preserving closedness, combinator laws, weak reduction,
   and the unconditional forward `BetaStar (skiToLam (lamToSKI t)) t` round-trip.
4. **W. W. Tait's (1967) logical-relations strong normalization and W. A. Howard's (1969/1980)
   Curry–Howard isomorphism (`iff`) for simply typed lambda calculus (`STLC`):** simple types
   (`SimpleTy`), typing (`HasSimpleType`), subject reduction, Tait's reducibility predicate
   (`TaitReducible`) proving unconditional strong normalization `Acc (fun s r => BetaStep r s) t`,
   computable leftmost-outermost reducer (`betaStepLeftmost`) yielding unique typed `β`-normal
   forms (`∃!`) and untypability of `lamOmega`, `curryY`, and `turingTheta`, and the three-way
   equivalence between `STLC` term inhabitation, natural-deduction `ImpIPCProvable`, and
   Hilbert-style `S`/`K` `ImpHilbertProvable`, together with non-inhabitation of Peirce's law
   `peirceTy p q` for `p ≠ q` and inhabitation for `p = q`.

## Relationship to Mathlib, `cslib`, and repository modules

This module imports `Cslib.Foundations.Relation.Confluence` alongside `CslibFrontier.Init` and
reuses its canonical zero-`Real`, zero-`Complex` abstract-rewriting API (`Relation.Join`,
`Relation.Diamond`, `Relation.LocallyConfluent`, `Relation.Confluent`, `Relation.ChurchRosser`,
`Relation.Normal`, `Relation.Terminating`, `Relation.Diamond.to_confluent`,
`Relation.confluent_iff_churchRosser`, `Relation.ChurchRosser.normal_eq`, and Newman's lemma
`Relation.LocallyConfluent.terminating_toConfluent`) together with `Mathlib.Logic.Relation` and
core `List` indexing lemmas. Upstream `cslib` separately develops locally nameless lambda calculi
parameterized by fresh-name supplies (`Cslib.Languages.LambdaCalculus.LocallyNameless.*`) and `SKI`
combinators without a two-way de Bruijn `λ ↔ SKI` round-trip (`Cslib.Languages.CombinatoryLogic.*`);
the present module provides a zero-`Real` pure de Bruijn development coupling Hindley's sharpness
counterexample with computable Takahashi complete developments, `λ ↔ SKI` completeness and
`I = S K K` elimination, Tait strong normalization with a computable leftmost-outermost reducer,
and the Curry–Howard / Hilbert `S`/`K` / Peirce separation. Within `CslibFrontier`,
`CslibFrontier/Foundations/Logic/Function/` covers function iteration and update helpers, while
`CslibFrontier/Foundations/Analysis/NewmanRational.lean`,
`CslibFrontier/Computability/Communication/Newman.lean`, and
`CslibFrontier/Computability/Circuit/Frontier/Layouts/Gaussian/CostLambda.lean` address unrelated
analytic, communication-complexity, and Gaussian circuit-cost topics.

## Main definitions

* `HindleyFour`, `HindleyStep`.
* `LamTerm`, `lamShift`, `lamSubst`, `lamClosedAt`, `IsClosedLam`, `BetaStep`, `BetaStar`,
  `BetaConv`, `IsBetaNormal`, `ParBeta`, `takahashiComplete`, `lamTrue`, `lamFalse`, `curryY`,
  `turingHalf`, `turingTheta`, `lamDelta`, `lamOmega`.
* `SKITerm`, `skiClosedAt`, `IsClosedSKI`, `skiSubst`, `SKIWeakStep`, `SKIWeakStar`,
  `SKIWeakConv`, `SKIParWeak`, `skiTakahashi`, `skiDerivedI`, `skiIsIFree`, `skiElimI`,
  `skiAbstract`, `lamToSKI`, `skiToLam`.
* `SimpleTy`, `HasSimpleType`, `TaitReducible`, `betaStepLeftmost`, `ImpIPCProvable`,
  `ImpHilbertProvable`, `peirceTy`.

## Main results

* `confluent_of_diamond_sandwich`: diamond sandwich confluence over `Relation.Diamond` and
  `Relation.Confluent`.
* `hindley_locallyConfluent_not_confluent`: J. R. Hindley's four-element sharpness counterexample
  to Newman's lemma.
* `lamShift_zero`, `lamShift_lamShift`, `lamSubst_lamShift_cancel`,
  `lamSubst_bvar_lamShift_succ`, `lamShift_of_closedAt`, `lamSubst_comp`: de Bruijn shift,
  cancellation, closedness, and general substitution-composition laws.
* `takahashi_triangle_and_parBeta_diamond`: M. Takahashi's (1995) triangle and `Relation.Diamond`
  properties for `ParBeta`.
* `church_rosser_beta_confluence`: A. Church and J. B. Rosser's (1936) confluence theorem and
  normal-form uniqueness up to `BetaConv`.
* `lam_equational_consistency`: equational consistency `¬ BetaConv lamTrue lamFalse`.
* `fixedPoint_combinators_and_omega_divergent`: fixed-point laws for `curryY` and `turingTheta`
  and non-normalization of `lamOmega`, `curryY`, and `turingTheta`.
* `skiWeak_confluence_and_derivedI`: Takahashi confluence and consistency of `SKIWeakStep` and
  `I = S K K` elimination.
* `skiClosedAt_skiAbstract_iff`, `skiWeakStar_skiAbstract`, `lamClosedAt_iff_skiClosedAt_lamToSKI`,
  `skiClosedAt_iff_lamClosedAt_skiToLam`, `skiToLam_simulates_skiWeakStar`,
  `skiToLam_lamToSKI_betaStar`, `lamToSKI_skiToLam_comb_laws`: Schönfinkel–Curry combinatory
  completeness and two-way `λ ↔ SKI` translation with unconditional `BetaStar` round-trip.
* `stlc_subject_reduction`: type preservation under `BetaStep`/`BetaStar` and context closedness.
* `tait_stlc_strong_normalization`: W. W. Tait's (1967) logical-relations strong normalization
  theorem for `STLC`.
* `stlc_existsUnique_normalForm_and_untypable`: unique typed `β`-normal forms (`∃!`) via
  `betaStepLeftmost` and untypability of `lamOmega`, `curryY`, and `turingTheta`.
* `curry_howard_isomorphism_iff`: W. A. Howard's Curry–Howard equivalence (`iff`), Hilbert `S`/`K`
  equivalence, and Peirce's law non-inhabitation (`p ≠ q`) vs. inhabitation (`p = q`).

## References

* M. Schönfinkel (1924), *Über die Bausteine der mathematischen Logik*, Math. Ann. 92.
* A. Church and J. B. Rosser (1936), *Some properties of conversion*, Trans. Amer. Math. Soc. 39.
* A. M. Turing (1937), *The p-function in λ-K-conversion*, J. Symbolic Logic 2(4), 164.
* M. H. A. Newman (1942), *On theories with a combinatorial definition of "equivalence"*, Ann. of
  Math. 43.
* H. B. Curry and R. Feys (1958), *Combinatory Logic*, Vol. I, North-Holland.
* W. W. Tait (1967), *Intensional interpretations of functionals of finite type I*, J. Symbolic
  Logic 32.
* N. G. de Bruijn (1972), *Lambda calculus notation with nameless dummies, a tool for automatic
  formula manipulation, with application to the Church-Rosser theorem*, Indag. Math. 34.
* W. A. Howard (1980; circulated 1969), *The formulae-as-types notion of construction*, in *To
  H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism*, Academic Press.
* G. Huet (1980), *Confluent reductions: abstract properties and applications to term rewriting
  systems*, J. ACM 27.
* H. P. Barendregt (1984), *The Lambda Calculus: Its Syntax and Semantics*, North-Holland.
* M. Takahashi (1995), *Parallel reductions in λ-calculus*, Inform. and Comput. 118.
* J. R. Hindley and J. P. Seldin (2008), *Lambda-Calculus and Combinators: An Introduction*,
  Cambridge University Press.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Logic.ChurchRosserAndTaitSTLC

universe u

/-! ### 1. Diamond-sandwich confluence and Hindley's sharpness counterexample -/

/-- **Diamond Sandwich Confluence:** if `R ⊆ S ⊆ R*` and `S` has the one-step diamond property
`Relation.Diamond S`, then `R` is confluent (`Relation.Confluent R`). -/
theorem confluent_of_diamond_sandwich {α : Type u} {R S : α → α → Prop}
    (hD : Relation.Diamond S)
    (hRS : ∀ a b : α, R a b → S a b)
    (hSR : ∀ a b : α, S a b → Relation.ReflTransGen R a b) :
    Relation.Confluent R := by
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := hD.to_confluent
    (Relation.ReflTransGen.mono hRS _ _ hab) (Relation.ReflTransGen.mono hRS _ _ hac)
  exact ⟨d, Relation.reflTransGen_closed hSR _ _ hbd, Relation.reflTransGen_closed hSR _ _ hcd⟩

/-- Carrier of J. R. Hindley's four-element rewriting system `leftNF ← leftLoop ⇄ rightLoop →
rightNF`. -/
inductive HindleyFour : Type where
  | leftNF : HindleyFour
  | leftLoop : HindleyFour
  | rightLoop : HindleyFour
  | rightNF : HindleyFour
  deriving @[expose] DecidableEq, Repr

/-- Single-step relation for Hindley's locally confluent, non-confluent, non-terminating system. -/
@[expose] def HindleyStep : HindleyFour → HindleyFour → Prop
  | .leftLoop, .leftNF => True
  | .leftLoop, .rightLoop => True
  | .rightLoop, .leftLoop => True
  | .rightLoop, .rightNF => True
  | _, _ => False

/-- **Hindley's Sharpness Counterexample to Newman's Lemma:** `HindleyStep` is locally confluent
(`Relation.LocallyConfluent`) yet neither confluent (`Relation.Confluent`) nor terminating
(`Relation.Terminating`). -/
theorem hindley_locallyConfluent_not_confluent :
    Relation.LocallyConfluent HindleyStep ∧
      ¬ Relation.Confluent HindleyStep ∧
      ¬ Relation.Terminating HindleyStep ∧
      Relation.ReflTransGen HindleyStep .leftLoop .leftNF ∧
      Relation.ReflTransGen HindleyStep .leftLoop .rightNF ∧
      Relation.Normal HindleyStep .leftNF ∧
      Relation.Normal HindleyStep .rightNF := by
  have hRL : Relation.ReflTransGen HindleyStep .rightLoop .leftNF :=
    Relation.ReflTransGen.head (show HindleyStep .rightLoop .leftLoop from trivial)
      (.single (show HindleyStep .leftLoop .leftNF from trivial))
  have hLR : Relation.ReflTransGen HindleyStep .leftLoop .rightNF :=
    Relation.ReflTransGen.head (show HindleyStep .leftLoop .rightLoop from trivial)
      (.single (show HindleyStep .rightLoop .rightNF from trivial))
  have hlc : Relation.LocallyConfluent HindleyStep := by
    intro a b c hab hac
    cases a <;> cases b <;> cases c <;> simp only [HindleyStep] at hab hac
    · exact ⟨.leftNF, .refl, .refl⟩
    · exact ⟨.leftNF, .refl, hRL⟩
    · exact ⟨.leftNF, hRL, .refl⟩
    · exact ⟨.rightLoop, .refl, .refl⟩
    · exact ⟨.leftLoop, .refl, .refl⟩
    · exact ⟨.rightNF, hLR, .refl⟩
    · exact ⟨.rightNF, .refl, hLR⟩
    · exact ⟨.rightNF, .refl, .refl⟩
  have hL : Relation.ReflTransGen HindleyStep .leftLoop .leftNF := .single trivial
  have hR : Relation.ReflTransGen HindleyStep .leftLoop .rightNF := hLR
  have hnL : Relation.Normal HindleyStep .leftNF :=
    (Relation.normal_iff HindleyStep .leftNF).mpr fun b hb => by cases b <;> exact hb
  have hnR : Relation.Normal HindleyStep .rightNF :=
    (Relation.normal_iff HindleyStep .rightNF).mpr fun b hb => by cases b <;> exact hb
  have hnotConf : ¬ Relation.Confluent HindleyStep := by
    intro hConf
    have hEqv : Relation.EqvGen HindleyStep .leftNF .rightNF :=
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.reflTransGen_le_eqvGen HindleyStep _ _ hL))
        (Relation.reflTransGen_le_eqvGen HindleyStep _ _ hR)
    have heq : HindleyFour.leftNF = .rightNF :=
      Relation.ChurchRosser.normal_eq hConf.to_churchRosser hnL hnR hEqv
    cases heq
  have hnotTerm : ¬ Relation.Terminating HindleyStep := fun ht =>
    hnotConf (hlc.terminating_toConfluent ht)
  exact ⟨hlc, hnotConf, hnotTerm, hL, hR, hnL, hnR⟩

/-! ### 2. De Bruijn untyped `λ`-calculus, Takahashi complete development, and Church–Rosser -/

/-- Computable untyped lambda terms in N. G. de Bruijn's (1972) nameless representation. -/
inductive LamTerm : Type where
  | bvar : ℕ → LamTerm
  | lam : LamTerm → LamTerm
  | app : LamTerm → LamTerm → LamTerm
  deriving @[expose] DecidableEq, Repr

/-- Computable de Bruijn index shift `lamShift d c t`: increments free indices `≥ c` by `d`. -/
@[expose] def lamShift (d c : ℕ) : LamTerm → LamTerm
  | .bvar i => if i < c then .bvar i else .bvar (i + d)
  | .lam body => .lam (lamShift d (c + 1) body)
  | .app f a => .app (lamShift d c f) (lamShift d c a)

/-- Computable capture-avoiding de Bruijn substitution `lamSubst j s t`. -/
@[expose] def lamSubst (j : ℕ) (s : LamTerm) : LamTerm → LamTerm
  | .bvar i => if i = j then s else if j < i then .bvar (i - 1) else .bvar i
  | .lam body => .lam (lamSubst (j + 1) (lamShift 1 0 s) body)
  | .app f a => .app (lamSubst j s f) (lamSubst j s a)

/-- Computable Boolean check that all free de Bruijn indices of `t` lie strictly below `k`. -/
@[expose] def lamClosedAt (k : ℕ) : LamTerm → Bool
  | .bvar i => decide (i < k)
  | .lam body => lamClosedAt (k + 1) body
  | .app f a => lamClosedAt k f && lamClosedAt k a

/-- Closedness predicate for untyped lambda terms (no free de Bruijn variables). -/
@[expose] def IsClosedLam (t : LamTerm) : Prop :=
  lamClosedAt 0 t = true

/-- Shifting by `0` at any cutoff leaves a de Bruijn term unchanged. -/
theorem lamShift_zero (t : LamTerm) (c : ℕ) : lamShift 0 c t = t := by
  induction t generalizing c with
  | bvar i =>
    simp only [lamShift, Nat.add_zero]
    split_ifs <;> rfl
  | lam body ih =>
    simp only [lamShift]
    exact congrArg LamTerm.lam (ih (c + 1))
  | app f a ihf iha =>
    simp only [lamShift]
    rw [ihf c, iha c]

/-- Commutation law for nested de Bruijn shifts at ordered cutoffs `c₁ ≤ c₂`. -/
theorem lamShift_lamShift (t : LamTerm) (d₁ d₂ c₁ c₂ : ℕ) (hc : c₁ ≤ c₂) :
    lamShift d₁ c₁ (lamShift d₂ c₂ t) = lamShift d₂ (c₂ + d₁) (lamShift d₁ c₁ t) := by
  induction t generalizing c₁ c₂ with
  | bvar i =>
    simp only [lamShift]
    split_ifs <;> simp only [lamShift] <;> split_ifs <;> first | rfl | (congr 1; omega)
  | lam body ih =>
    simp only [lamShift]
    congr 1
    rw [ih (c₁ + 1) (c₂ + 1) (by omega), Nat.add_right_comm]
  | app f a ihf iha =>
    simp only [lamShift]
    rw [ihf c₁ c₂ hc, iha c₁ c₂ hc]

/-- Substituting at cutoff `c` into a `1`-shifted term cancels the shift. -/
theorem lamSubst_lamShift_cancel (t s : LamTerm) (c : ℕ) :
    lamSubst c s (lamShift 1 c t) = t := by
  induction t generalizing s c with
  | bvar i =>
    simp only [lamShift]
    split_ifs <;> simp only [lamSubst] <;> split_ifs <;> first | rfl | (congr 1; omega)
  | lam body ih =>
    simp only [lamShift, lamSubst]
    exact congrArg LamTerm.lam (ih (lamShift 1 0 s) (c + 1))
  | app f a ihf iha =>
    simp only [lamShift, lamSubst]
    rw [ihf s c, iha s c]

/-- Substituting `bvar c` at `c` into `lamShift 1 (c + 1) t` recovers `t`. -/
theorem lamSubst_bvar_lamShift_succ (t : LamTerm) (c : ℕ) :
    lamSubst c (.bvar c) (lamShift 1 (c + 1) t) = t := by
  induction t generalizing c with
  | bvar i =>
    simp only [lamShift]
    split_ifs <;> simp only [lamSubst] <;> split_ifs <;> first | rfl | (congr 1; omega)
  | lam body ih =>
    simp only [lamShift, lamSubst, Nat.not_lt_zero, ↓reduceIte]
    exact congrArg LamTerm.lam (ih (c + 1))
  | app f a ihf iha =>
    simp only [lamShift, lamSubst]
    rw [ihf c, iha c]

/-- Shifting above the free-variable bound `k ≤ c` leaves `t` unchanged. -/
theorem lamShift_of_closedAt (t : LamTerm) (k d c : ℕ)
    (ht : lamClosedAt k t = true) (hkc : k ≤ c) : lamShift d c t = t := by
  induction t generalizing k c with
  | bvar i =>
    simp only [lamClosedAt, decide_eq_true_eq] at ht
    simp only [lamShift]
    split_ifs <;> first | rfl | omega
  | lam body ih =>
    simp only [lamClosedAt] at ht
    simp only [lamShift]
    exact congrArg LamTerm.lam (ih (k + 1) (c + 1) ht (by omega))
  | app f a ihf iha =>
    simp only [lamClosedAt, Bool.and_eq_true] at ht
    simp only [lamShift]
    rw [ihf k c ht.left hkc, iha k c ht.right hkc]

private theorem lamSubst_of_closedAt (t s : LamTerm) (k j : ℕ)
    (ht : lamClosedAt k t = true) (hkj : k ≤ j) : lamSubst j s t = t := by
  induction t generalizing s k j with
  | bvar i =>
    simp only [lamClosedAt, decide_eq_true_eq] at ht
    simp only [lamSubst]
    split_ifs <;> first | rfl | omega
  | lam body ih =>
    simp only [lamClosedAt] at ht
    simp only [lamSubst]
    exact congrArg LamTerm.lam (ih (lamShift 1 0 s) (k + 1) (j + 1) ht (by omega))
  | app f a ihf iha =>
    simp only [lamClosedAt, Bool.and_eq_true] at ht
    simp only [lamSubst]
    rw [ihf s k j ht.left hkj, iha s k j ht.right hkj]

private theorem lamClosedAt_mono {t : LamTerm} {k₁ k₂ : ℕ}
    (ht : lamClosedAt k₁ t = true) (hk : k₁ ≤ k₂) : lamClosedAt k₂ t = true := by
  induction t generalizing k₁ k₂ with
  | bvar i =>
    simp only [lamClosedAt, decide_eq_true_eq] at ht ⊢
    omega
  | lam body ih =>
    simp only [lamClosedAt] at ht ⊢
    exact ih ht (by omega)
  | app f a ihf iha =>
    simp only [lamClosedAt, Bool.and_eq_true] at ht ⊢
    exact ⟨ihf ht.left hk, iha ht.right hk⟩

private theorem lamShift_lamSubst_low (t s : LamTerm) (d c j : ℕ) (hcj : c ≤ j) :
    lamShift d c (lamSubst j s t) = lamSubst (j + d) (lamShift d c s) (lamShift d c t) := by
  induction t generalizing s c j with
  | bvar i =>
    simp only [lamShift, lamSubst]
    split_ifs <;> simp only [lamShift, lamSubst] <;> split_ifs <;> first | rfl | (congr 1; omega)
  | lam body ih =>
    simp only [lamShift, lamSubst]
    congr 1
    rw [ih (lamShift 1 0 s) (c + 1) (j + 1) (by omega),
      ← lamShift_lamShift s 1 d 0 c (Nat.zero_le c), Nat.add_right_comm]
  | app f a ihf iha =>
    simp only [lamShift, lamSubst]
    rw [ihf s c j hcj, iha s c j hcj]

private theorem lamShift_lamSubst_high (t s : LamTerm) (d c j : ℕ) (hjc : j ≤ c) :
    lamShift d c (lamSubst j s t) = lamSubst j (lamShift d c s) (lamShift d (c + 1) t) := by
  induction t generalizing s c j with
  | bvar i =>
    simp only [lamShift, lamSubst]
    split_ifs <;> simp only [lamShift, lamSubst] <;> split_ifs <;> first | rfl | (congr 1; omega)
  | lam body ih =>
    simp only [lamShift, lamSubst]
    congr 1
    rw [ih (lamShift 1 0 s) (c + 1) (j + 1) (by omega),
      ← lamShift_lamShift s 1 d 0 c (Nat.zero_le c)]
  | app f a ihf iha =>
    simp only [lamShift, lamSubst]
    rw [ihf s c j hjc, iha s c j hjc]

/-- General de Bruijn substitution-composition law for ordered indices `i ≤ j`. -/
theorem lamSubst_comp (t s₁ s₂ : LamTerm) (i j : ℕ) (hij : i ≤ j) :
    lamSubst j s₂ (lamSubst i s₁ t) =
      lamSubst i (lamSubst j s₂ s₁) (lamSubst (j + 1) (lamShift 1 i s₂) t) := by
  induction t generalizing s₁ s₂ i j with
  | bvar x =>
    simp only [lamSubst]
    by_cases hxi : x = i
    · subst hxi
      have h1 : ¬ x = j + 1 := by omega
      have h2 : ¬ j + 1 < x := by omega
      simp only [↓reduceIte, h1, h2, lamSubst]
    · by_cases hxj : x = j + 1
      · subst hxj
        have hlt : i < j + 1 := by omega
        have heq : j + 1 - 1 = j := by omega
        simp only [hxi, hlt, ↓reduceIte, lamSubst, heq]
        exact (lamSubst_lamShift_cancel s₂ (lamSubst j s₂ s₁) i).symm
      · by_cases hix : i < x
        · by_cases hjx : j + 1 < x
          · have hgt : j < x - 1 := by omega
            have hne : ¬ x - 1 = j := by omega
            have hgt' : i < x - 1 := by omega
            have hne' : ¬ x - 1 = i := by omega
            simp only [hxi, hix, hxj, hjx, ↓reduceIte, lamSubst, hne, hgt, hne', hgt']
          · have hlt : ¬ j < x - 1 := by omega
            have hne : ¬ x - 1 = j := by omega
            simp only [hxi, hix, hxj, hjx, ↓reduceIte, lamSubst, hne, hlt]
        · have hne : ¬ x = j := by omega
          have hlt : ¬ j < x := by omega
          have hlt' : ¬ j + 1 < x := by omega
          simp only [hxi, hix, hxj, hlt', ↓reduceIte, lamSubst, hne, hlt]
  | lam body ih =>
    simp only [lamSubst]
    congr 1
    rw [ih (lamShift 1 0 s₁) (lamShift 1 0 s₂) (i + 1) (j + 1) (by omega),
      ← lamShift_lamSubst_low s₁ s₂ 1 0 j (Nat.zero_le j),
      ← lamShift_lamShift s₂ 1 1 0 i (Nat.zero_le i)]
  | app f a ihf iha =>
    simp only [lamSubst]
    rw [ihf s₁ s₂ i j hij, iha s₁ s₂ i j hij]

/-- Full single-step `β`-reduction on untyped de Bruijn `LamTerm`s. -/
inductive BetaStep : LamTerm → LamTerm → Prop where
  | beta (body arg : LamTerm) : BetaStep (.app (.lam body) arg) (lamSubst 0 arg body)
  | lam {body body' : LamTerm} : BetaStep body body' → BetaStep (.lam body) (.lam body')
  | appL {f f' : LamTerm} (a : LamTerm) : BetaStep f f' → BetaStep (.app f a) (.app f' a)
  | appR (f : LamTerm) {a a' : LamTerm} : BetaStep a a' → BetaStep (.app f a) (.app f a')

/-- Multi-step `β`-reduction `Relation.ReflTransGen BetaStep`. -/
@[expose] def BetaStar : LamTerm → LamTerm → Prop :=
  Relation.ReflTransGen BetaStep

/-- Symmetric-reflexive-transitive `β`-conversion `Relation.EqvGen BetaStep`. -/
@[expose] def BetaConv : LamTerm → LamTerm → Prop :=
  Relation.EqvGen BetaStep

/-- A `LamTerm` is in `β`-normal form when it admits no `BetaStep`. -/
@[expose] def IsBetaNormal (t : LamTerm) : Prop :=
  ∀ s : LamTerm, ¬ BetaStep t s

/-- Tait–Martin-Löf parallel `β`-reduction contracting any set of existing redexes in parallel. -/
inductive ParBeta : LamTerm → LamTerm → Prop where
  | bvar (i : ℕ) : ParBeta (.bvar i) (.bvar i)
  | lam {b b' : LamTerm} : ParBeta b b' → ParBeta (.lam b) (.lam b')
  | app {f f' a a' : LamTerm} : ParBeta f f' → ParBeta a a' → ParBeta (.app f a) (.app f' a')
  | beta {b b' a a' : LamTerm} :
      ParBeta b b' → ParBeta a a' → ParBeta (.app (.lam b) a) (lamSubst 0 a' b')

/-- M. Takahashi's (1995) computable complete development simultaneously contracting all visible
`β`-redexes of a `LamTerm`. -/
@[expose] def takahashiComplete : LamTerm → LamTerm
  | .bvar i => .bvar i
  | .lam body => .lam (takahashiComplete body)
  | .app (.lam body) a => lamSubst 0 (takahashiComplete a) (takahashiComplete body)
  | .app f a => .app (takahashiComplete f) (takahashiComplete a)

private theorem betaStar_lam {a b : LamTerm} (h : BetaStar a b) : BetaStar (.lam a) (.lam b) :=
  Relation.ReflTransGen.lift (p := BetaStep) LamTerm.lam (fun _ _ hs => .lam hs) _ _ h

private theorem betaStar_appL {f f' : LamTerm} (a : LamTerm) (h : BetaStar f f') :
    BetaStar (.app f a) (.app f' a) :=
  Relation.ReflTransGen.lift (p := BetaStep) (fun x => LamTerm.app x a)
    (fun _ _ hs => .appL a hs) _ _ h

private theorem betaStar_appR (f : LamTerm) {a a' : LamTerm} (h : BetaStar a a') :
    BetaStar (.app f a) (.app f a') :=
  Relation.ReflTransGen.lift (p := BetaStep) (LamTerm.app f) (fun _ _ hs => .appR f hs) _ _ h

private theorem betaStep_shift {t s : LamTerm} (d c : ℕ) (h : BetaStep t s) :
    BetaStep (lamShift d c t) (lamShift d c s) := by
  induction h generalizing c with
  | beta body arg =>
    simp only [lamShift]
    rw [lamShift_lamSubst_high body arg d c 0 (Nat.zero_le c)]
    exact .beta _ _
  | lam _ ih => exact .lam (ih (c + 1))
  | appL a _ ih => exact .appL (lamShift d c a) (ih c)
  | appR f _ ih => exact .appR (lamShift d c f) (ih c)

private theorem betaStar_lift {F : LamTerm → LamTerm}
    (hF : ∀ {a b}, BetaStep a b → BetaStep (F a) (F b)) {a b : LamTerm} (h : BetaStar a b) :
    BetaStar (F a) (F b) :=
  Relation.ReflTransGen.lift F (fun _ _ hs => hF hs) _ _ h

private theorem parBeta_refl (t : LamTerm) : ParBeta t t := by
  induction t with
  | bvar i => exact .bvar i
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha

private theorem betaStep_to_parBeta {t s : LamTerm} (h : BetaStep t s) : ParBeta t s := by
  induction h with
  | beta body arg => exact .beta (parBeta_refl body) (parBeta_refl arg)
  | lam _ ih => exact .lam ih
  | appL a _ ih => exact .app ih (parBeta_refl a)
  | appR f _ ih => exact .app (parBeta_refl f) ih

private theorem parBeta_to_betaStar {t s : LamTerm} (h : ParBeta t s) : BetaStar t s := by
  induction h with
  | bvar _ => exact .refl
  | lam _ ih => exact betaStar_lam ih
  | app _ _ ihf iha => exact (betaStar_appL _ ihf).trans (betaStar_appR _ iha)
  | beta _ _ ihb iha =>
    exact ((betaStar_appL _ (betaStar_lam ihb)).trans (betaStar_appR _ iha)).tail (.beta _ _)

private theorem parBeta_shift (d c : ℕ) {t t' : LamTerm} (h : ParBeta t t') :
    ParBeta (lamShift d c t) (lamShift d c t') := by
  induction h generalizing c with
  | bvar i => exact parBeta_refl _
  | lam _ ih => exact .lam (ih (c + 1))
  | app _ _ ihf iha => exact .app (ihf c) (iha c)
  | beta _ _ ihb iha =>
    simp only [lamShift]
    rw [lamShift_lamSubst_high _ _ d c 0 (Nat.zero_le c)]
    exact .beta (ihb (c + 1)) (iha c)

private theorem parBeta_subst {j : ℕ} {s s' t t' : LamTerm}
    (hs : ParBeta s s') (ht : ParBeta t t') : ParBeta (lamSubst j s t) (lamSubst j s' t') := by
  induction ht generalizing j s s' with
  | bvar i =>
    simp only [lamSubst]
    split_ifs
    · exact hs
    · exact .bvar (i - 1)
    · exact .bvar i
  | lam _ ih =>
    exact .lam (ih (parBeta_shift 1 0 hs))
  | app _ _ ihf iha =>
    exact .app (ihf hs) (iha hs)
  | beta _ _ ihb iha =>
    simp only [lamSubst]
    rw [lamSubst_comp _ _ s' 0 j (Nat.zero_le j)]
    exact .beta (ihb (parBeta_shift 1 0 hs)) (iha hs)

private theorem parBeta_takahashi {t s : LamTerm} (h : ParBeta t s) :
    ParBeta s (takahashiComplete t) := by
  induction h with
  | bvar i => exact .bvar i
  | lam _ ih => exact .lam ih
  | beta _ _ ihb iha => exact parBeta_subst iha ihb
  | @app f f' a a' hf _ ihf iha =>
    cases f with
    | bvar i => exact .app ihf iha
    | app f₁ f₂ => exact .app ihf iha
    | lam body =>
      cases hf with
      | lam _ =>
        cases ihf with
        | lam ihb => exact .beta ihb iha

/-- **M. Takahashi's (1995) Triangle Property and Diamond Lemma for `ParBeta`.** -/
theorem takahashi_triangle_and_parBeta_diamond :
    (∀ t : LamTerm, ParBeta t t) ∧
    (∀ {t s : LamTerm}, BetaStep t s → ParBeta t s) ∧
    (∀ {t s : LamTerm}, ParBeta t s → BetaStar t s) ∧
    (∀ {j : ℕ} {s s' t t' : LamTerm},
      ParBeta s s' → ParBeta t t' → ParBeta (lamSubst j s t) (lamSubst j s' t')) ∧
    (∀ {t s : LamTerm}, ParBeta t s → ParBeta s (takahashiComplete t)) ∧
    Relation.Diamond ParBeta :=
  ⟨parBeta_refl,
    betaStep_to_parBeta,
    parBeta_to_betaStar,
    fun hs ht => parBeta_subst hs ht,
    parBeta_takahashi,
    fun {a _ _} h₁ h₂ => ⟨takahashiComplete a, parBeta_takahashi h₁, parBeta_takahashi h₂⟩⟩

/-- **A. Church and J. B. Rosser's (1936) Confluence Theorem and Uniqueness of `β`-Normal Forms.**
-/
theorem church_rosser_beta_confluence :
    Relation.Confluent BetaStep ∧
      Relation.ChurchRosser BetaStep ∧
      (∀ {n₁ n₂ : LamTerm}, IsBetaNormal n₁ → IsBetaNormal n₂ → BetaConv n₁ n₂ → n₁ = n₂) := by
  have hTak := takahashi_triangle_and_parBeta_diamond
  have hConf : Relation.Confluent BetaStep :=
    confluent_of_diamond_sandwich hTak.right.right.right.right.right
      (fun _ _ h => betaStep_to_parBeta h) (fun _ _ h => parBeta_to_betaStar h)
  have hCR : Relation.ChurchRosser BetaStep := hConf.to_churchRosser
  refine ⟨hConf, hCR, fun hn₁ hn₂ hconv => ?_⟩
  exact Relation.ChurchRosser.normal_eq hCR ((Relation.normal_iff BetaStep _).mpr hn₁)
    ((Relation.normal_iff BetaStep _).mpr hn₂) hconv

/-- Church Boolean `true := λx. λy. x`. -/
@[expose] def lamTrue : LamTerm :=
  .lam (.lam (.bvar 1))

/-- Church Boolean `false := λx. λy. y`. -/
@[expose] def lamFalse : LamTerm :=
  .lam (.lam (.bvar 0))

/-- **Equational Consistency of Untyped `λ`-Calculus (`¬ BetaConv lamTrue lamFalse`).** -/
theorem lam_equational_consistency :
    IsClosedLam lamTrue ∧
      IsClosedLam lamFalse ∧
      IsBetaNormal lamTrue ∧
      IsBetaNormal lamFalse ∧
      ¬ BetaConv lamTrue lamFalse := by
  have hnT : IsBetaNormal lamTrue := by
    intro s h
    cases h with | lam h => cases h with | lam h => cases h
  have hnF : IsBetaNormal lamFalse := by
    intro s h
    cases h with | lam h => cases h with | lam h => cases h
  refine ⟨rfl, rfl, hnT, hnF, fun hconv => ?_⟩
  have heq := church_rosser_beta_confluence.right.right hnT hnF hconv
  cases heq

/-- H. B. Curry's fixed-point combinator `Y := λf. (λx. f (x x)) (λx. f (x x))`. -/
@[expose] def curryY : LamTerm :=
  .lam (.app (.lam (.app (.bvar 1) (.app (.bvar 0) (.bvar 0))))
    (.lam (.app (.bvar 1) (.app (.bvar 0) (.bvar 0)))))

/-- Helper half `A := λx. λy. y (x x y)` of A. M. Turing's fixed-point combinator. -/
@[expose] def turingHalf : LamTerm :=
  .lam (.lam (.app (.bvar 0) (.app (.app (.bvar 1) (.bvar 1)) (.bvar 0))))

/-- A. M. Turing's (1937) call-by-name fixed-point combinator `Θ := A A`. -/
@[expose] def turingTheta : LamTerm :=
  .app turingHalf turingHalf

/-- Self-application combinator `Δ := λx. x x`. -/
@[expose] def lamDelta : LamTerm :=
  .lam (.app (.bvar 0) (.bvar 0))

/-- Divergent self-application redex `Ω := (λx. x x) (λx. x x)`. -/
@[expose] def lamOmega : LamTerm :=
  .app lamDelta lamDelta

private def curryW : LamTerm :=
  .lam (.app (.bvar 1) (.app (.bvar 0) (.bvar 0)))

private def appVar0 : ℕ → LamTerm → LamTerm
  | 0, t => t
  | n + 1, t => .app (.bvar 0) (appVar0 n t)

private theorem isBetaNormal_curryW : IsBetaNormal curryW := by
  intro s h
  cases h with
  | lam h =>
    cases h with
    | appL _ h => cases h
    | appR _ h =>
      cases h with
      | appL _ h => cases h
      | appR _ h => cases h

private theorem isBetaNormal_turingHalf : IsBetaNormal turingHalf := by
  intro s h
  cases h with
  | lam h =>
    cases h with
    | lam h =>
      cases h with
      | appL _ h => cases h
      | appR _ h =>
        cases h with
        | appL _ h =>
          cases h with
          | appL _ h => cases h
          | appR _ h => cases h
        | appR _ h => cases h

private theorem curry_chain_step (n : ℕ) :
    BetaStep (.lam (appVar0 n (.app curryW curryW)))
      (.lam (appVar0 (n + 1) (.app curryW curryW))) ∧
    (∀ s : LamTerm, BetaStep (.lam (appVar0 n (.app curryW curryW))) s →
      s = .lam (appVar0 (n + 1) (.app curryW curryW))) := by
  have hinner :
      BetaStep (appVar0 n (.app curryW curryW)) (appVar0 (n + 1) (.app curryW curryW)) ∧
      (∀ r : LamTerm, BetaStep (appVar0 n (.app curryW curryW)) r →
        r = appVar0 (n + 1) (.app curryW curryW)) := by
    induction n with
    | zero =>
      refine ⟨.beta _ _, fun r hr => ?_⟩
      cases hr with
      | beta => rfl
      | appL _ h => exact False.elim (isBetaNormal_curryW _ h)
      | appR _ h => exact False.elim (isBetaNormal_curryW _ h)
    | succ k ih =>
      refine ⟨.appR (.bvar 0) ih.left, fun r hr => ?_⟩
      cases hr with
      | appL _ h => cases h
      | appR _ h => exact congrArg (LamTerm.app (.bvar 0)) (ih.right _ h)
  refine ⟨.lam hinner.left, fun s hs => ?_⟩
  cases hs with
  | lam h => exact congrArg LamTerm.lam (hinner.right _ h)

private inductive IsThetaState : Bool → LamTerm → Prop where
  | theta : IsThetaState false turingTheta
  | lam {e : LamTerm} : IsThetaState true e → IsThetaState false (.lam e)
  | appTheta {u : LamTerm} : IsThetaState false u → IsThetaState true (.app u (.bvar 0))
  | appVar {e : LamTerm} : IsThetaState true e → IsThetaState true (.app (.bvar 0) e)

private theorem isThetaState_closedAt {b : Bool} {t : LamTerm} (h : IsThetaState b t) :
    lamClosedAt (if b then 1 else 0) t = true := by
  induction h with
  | theta => rfl
  | lam _ ih => exact ih
  | appTheta _ ih =>
    simp only [lamClosedAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lamClosedAt_mono ih (Nat.zero_le 1), Nat.zero_lt_one⟩
  | appVar _ ih =>
    simp only [lamClosedAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.zero_lt_one, ih⟩

private theorem isThetaState_subst_bvar0 {b : Bool} {t : LamTerm} (h : IsThetaState b t) :
    lamSubst 0 (.bvar 0) t = t := by
  induction h with
  | theta => exact lamSubst_of_closedAt turingTheta (.bvar 0) 0 0 rfl (Nat.le_refl 0)
  | lam h _ =>
    exact lamSubst_of_closedAt _ (.bvar 0) 0 0 (isThetaState_closedAt (.lam h)) (Nat.le_refl 0)
  | appTheta hu _ =>
    simp only [lamSubst, ite_true]
    exact congrArg (fun x => LamTerm.app x (.bvar 0))
      (lamSubst_of_closedAt _ (.bvar 0) 0 0 (isThetaState_closedAt hu) (Nat.le_refl 0))
  | appVar _ ih =>
    simp only [lamSubst, ite_true]
    exact congrArg (LamTerm.app (.bvar 0)) ih

private theorem isThetaState_not_normal {b : Bool} {t : LamTerm} (h : IsThetaState b t) :
    ¬ IsBetaNormal t := by
  induction h with
  | theta => exact fun hn => hn _ (.beta _ _)
  | lam _ ih => exact fun hn => ih (fun e' he' => hn (.lam e') (.lam he'))
  | appTheta _ ih => exact fun hn => ih (fun u' hu' => hn (.app u' (.bvar 0)) (.appL (.bvar 0) hu'))
  | appVar _ ih => exact fun hn => ih (fun e' he' => hn (.app (.bvar 0) e') (.appR (.bvar 0) he'))

private theorem isThetaState_step {b : Bool} {t t' : LamTerm}
    (ht : IsThetaState b t) (hs : BetaStep t t') : IsThetaState b t' := by
  induction ht generalizing t' with
  | theta =>
    cases hs with
    | beta => exact .lam (.appVar (.appTheta .theta))
    | appL _ h => exact False.elim (isBetaNormal_turingHalf _ h)
    | appR _ h => exact False.elim (isBetaNormal_turingHalf _ h)
  | lam _ ih =>
    cases hs with
    | lam h => exact .lam (ih h)
  | appTheta hu ih =>
    cases hs with
    | beta =>
      cases hu with
      | lam hb =>
        rw [isThetaState_subst_bvar0 hb]
        exact hb
    | appL _ h => exact .appTheta (ih h)
    | appR _ h => cases h
  | appVar _ ih =>
    cases hs with
    | appL _ h => cases h
    | appR _ h => exact .appVar (ih h)

/-- **Curry `Y`, Turing `Θ` Fixed-Point Laws, and Non-Normalizing `Ω, Y, Θ`.** -/
theorem fixedPoint_combinators_and_omega_divergent :
    IsClosedLam curryY ∧
      IsClosedLam turingTheta ∧
      IsClosedLam lamOmega ∧
      (∀ f : LamTerm, BetaConv (.app curryY f) (.app f (.app curryY f))) ∧
      (∀ f : LamTerm, BetaStar (.app turingTheta f) (.app f (.app turingTheta f))) ∧
      (∀ s : LamTerm, BetaStep lamOmega s ↔ s = lamOmega) ∧
      (¬ ∃ nf : LamTerm, BetaStar lamOmega nf ∧ IsBetaNormal nf) ∧
      (¬ ∃ nf : LamTerm, BetaStar curryY nf ∧ IsBetaNormal nf) ∧
      (¬ ∃ nf : LamTerm, BetaStar turingTheta nf ∧ IsBetaNormal nf) := by
  have hY : ∀ f : LamTerm, BetaConv (.app curryY f) (.app f (.app curryY f)) := by
    intro f
    let wf : LamTerm := .lam (.app (lamShift 1 0 f) (.app (.bvar 0) (.bvar 0)))
    have h₁ : BetaStep (.app curryY f) (.app wf wf) := .beta _ _
    have h₂ : BetaStep (.app wf wf) (.app f (.app wf wf)) := by
      have hb : BetaStep (.app wf wf)
          (.app (lamSubst 0 wf (lamShift 1 0 f)) (.app wf wf)) := .beta _ _
      rwa [lamSubst_lamShift_cancel f wf 0] at hb
    have h₃ : BetaStep (.app f (.app curryY f)) (.app f (.app wf wf)) := .appR f h₁
    exact .trans _ _ _ (.trans _ _ _ (.rel _ _ h₁) (.rel _ _ h₂)) (.symm _ _ (.rel _ _ h₃))
  have hTheta : ∀ f : LamTerm, BetaStar (.app turingTheta f) (.app f (.app turingTheta f)) := by
    intro f
    have h₁ : BetaStep (.app turingTheta f)
        (.app (.lam (.app (.bvar 0) (.app turingTheta (.bvar 0)))) f) := .appL f (.beta _ _)
    have h₂ : BetaStep (.app (.lam (.app (.bvar 0) (.app turingTheta (.bvar 0)))) f)
        (.app f (.app turingTheta f)) := by
      have hb : BetaStep (.app (.lam (.app (.bvar 0) (.app turingTheta (.bvar 0)))) f)
          (.app f (.app (lamSubst 0 f turingTheta) f)) := .beta _ _
      rwa [lamSubst_of_closedAt turingTheta f 0 0 rfl (Nat.le_refl 0)] at hb
    exact .head h₁ (.single h₂)
  have hOmStep : ∀ s : LamTerm, BetaStep lamOmega s ↔ s = lamOmega := by
    intro s
    constructor
    · intro h
      cases h with
      | beta => rfl
      | appL _ h =>
        cases h with
        | lam h =>
          cases h with
          | appL _ h => cases h
          | appR _ h => cases h
      | appR _ h =>
        cases h with
        | lam h =>
          cases h with
          | appL _ h => cases h
          | appR _ h => cases h
    · rintro rfl
      exact .beta _ _
  have hOmDiv : ¬ ∃ nf : LamTerm, BetaStar lamOmega nf ∧ IsBetaNormal nf := by
    rintro ⟨nf, hstar, hnf⟩
    have heq : nf = lamOmega := by
      clear hnf
      induction hstar with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        exact (hOmStep _).mp hstep
    subst heq
    exact hnf lamOmega ((hOmStep lamOmega).mpr rfl)
  have hYDiv : ¬ ∃ nf : LamTerm, BetaStar curryY nf ∧ IsBetaNormal nf := by
    rintro ⟨nf, hstar, hnf⟩
    have hreach : ∃ n : ℕ, nf = .lam (appVar0 n (.app curryW curryW)) := by
      clear hnf
      induction hstar with
      | refl => exact ⟨0, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨n, rfl⟩ := ih
        exact ⟨n + 1, (curry_chain_step n).right _ hstep⟩
    obtain ⟨n, rfl⟩ := hreach
    exact hnf _ (curry_chain_step n).left
  have hThetaDiv : ¬ ∃ nf : LamTerm, BetaStar turingTheta nf ∧ IsBetaNormal nf := by
    rintro ⟨nf, hstar, hnf⟩
    have hst : IsThetaState false nf := by
      clear hnf
      induction hstar with
      | refl => exact .theta
      | tail _ hstep ih => exact isThetaState_step ih hstep
    exact isThetaState_not_normal hst hnf
  exact ⟨rfl, rfl, rfl, hY, hTheta, hOmStep, hOmDiv, hYDiv, hThetaDiv⟩

/-! ### 3. M. Schönfinkel (1924) and H. B. Curry's `SKI` combinatory completeness -/

/-- Computable `SKI` combinator terms with free variable indices `var i`. -/
inductive SKITerm : Type where
  | combS : SKITerm
  | combK : SKITerm
  | combI : SKITerm
  | var : ℕ → SKITerm
  | app : SKITerm → SKITerm → SKITerm
  deriving @[expose] DecidableEq, Repr

/-- Computable check that all variable indices in an `SKITerm` lie strictly below `k`. -/
@[expose] def skiClosedAt (k : ℕ) : SKITerm → Bool
  | .var i => decide (i < k)
  | .app f a => skiClosedAt k f && skiClosedAt k a
  | _ => true

/-- Closedness predicate for `SKITerm`s (pure combinators with zero variables). -/
@[expose] def IsClosedSKI (e : SKITerm) : Prop :=
  skiClosedAt 0 e = true

/-- Computable de Bruijn variable substitution on `SKITerm`s. -/
@[expose] def skiSubst (j : ℕ) (a : SKITerm) : SKITerm → SKITerm
  | .var i => if i = j then a else if j < i then .var (i - 1) else .var i
  | .app e₁ e₂ => .app (skiSubst j a e₁) (skiSubst j a e₂)
  | e => e

/-- Single-step weak reduction on `SKITerm`s (`I x → x`, `K x y → x`, `S x y z → (x z) (y z)`). -/
inductive SKIWeakStep : SKITerm → SKITerm → Prop where
  | stepI (x : SKITerm) : SKIWeakStep (.app .combI x) x
  | stepK (x y : SKITerm) : SKIWeakStep (.app (.app .combK x) y) x
  | stepS (x y z : SKITerm) :
      SKIWeakStep (.app (.app (.app .combS x) y) z) (.app (.app x z) (.app y z))
  | appL {f f' : SKITerm} (a : SKITerm) : SKIWeakStep f f' → SKIWeakStep (.app f a) (.app f' a)
  | appR (f : SKITerm) {a a' : SKITerm} : SKIWeakStep a a' → SKIWeakStep (.app f a) (.app f a')

/-- Multi-step `SKI` weak reduction `Relation.ReflTransGen SKIWeakStep`. -/
@[expose] def SKIWeakStar : SKITerm → SKITerm → Prop :=
  Relation.ReflTransGen SKIWeakStep

/-- Symmetric-reflexive-transitive `SKI` weak conversion `Relation.EqvGen SKIWeakStep`. -/
@[expose] def SKIWeakConv : SKITerm → SKITerm → Prop :=
  Relation.EqvGen SKIWeakStep

/-- Parallel weak reduction on `SKITerm`s for Takahashi's confluence proof. -/
inductive SKIParWeak : SKITerm → SKITerm → Prop where
  | combS : SKIParWeak .combS .combS
  | combK : SKIParWeak .combK .combK
  | combI : SKIParWeak .combI .combI
  | var (i : ℕ) : SKIParWeak (.var i) (.var i)
  | app {f f' a a' : SKITerm} :
      SKIParWeak f f' → SKIParWeak a a' → SKIParWeak (.app f a) (.app f' a')
  | stepI {x x' : SKITerm} : SKIParWeak x x' → SKIParWeak (.app .combI x) x'
  | stepK {x x' y y' : SKITerm} :
      SKIParWeak x x' → SKIParWeak y y' → SKIParWeak (.app (.app .combK x) y) x'
  | stepS {x x' y y' z z' : SKITerm} :
      SKIParWeak x x' → SKIParWeak y y' → SKIParWeak z z' →
      SKIParWeak (.app (.app (.app .combS x) y) z) (.app (.app x' z') (.app y' z'))

/-- Computable Takahashi complete development for `SKI` weak reduction. -/
@[expose] def skiTakahashi : SKITerm → SKITerm
  | .combS => .combS
  | .combK => .combK
  | .combI => .combI
  | .var i => .var i
  | .app .combI z => skiTakahashi z
  | .app (.app .combK x) _ => skiTakahashi x
  | .app (.app (.app .combS x) y) z =>
      .app (.app (skiTakahashi x) (skiTakahashi z)) (.app (skiTakahashi y) (skiTakahashi z))
  | .app f z => .app (skiTakahashi f) (skiTakahashi z)

/-- Derived identity combinator `S K K` in the two-combinator `{S, K}` fragment. -/
@[expose] def skiDerivedI : SKITerm :=
  .app (.app .combS .combK) .combK

/-- Computable check that an `SKITerm` uses only `S`, `K`, variables, and application (zero `I`). -/
@[expose] def skiIsIFree : SKITerm → Bool
  | .combI => false
  | .app e₁ e₂ => skiIsIFree e₁ && skiIsIFree e₂
  | _ => true

/-- Computable projection eliminating `combI` by substituting `skiDerivedI = S K K`. -/
@[expose] def skiElimI : SKITerm → SKITerm
  | .combI => skiDerivedI
  | .app e₁ e₂ => .app (skiElimI e₁) (skiElimI e₂)
  | e => e

private theorem skiWeakStar_appL {f f' : SKITerm} (a : SKITerm) (h : SKIWeakStar f f') :
    SKIWeakStar (.app f a) (.app f' a) :=
  Relation.ReflTransGen.lift (p := SKIWeakStep) (fun x => SKITerm.app x a)
    (fun _ _ hs => .appL a hs) _ _ h

private theorem skiWeakStar_appR (f : SKITerm) {a a' : SKITerm} (h : SKIWeakStar a a') :
    SKIWeakStar (.app f a) (.app f a') :=
  Relation.ReflTransGen.lift (p := SKIWeakStep) (SKITerm.app f) (fun _ _ hs => .appR f hs) _ _ h

private theorem skiWeakStar_app {f f' a a' : SKITerm}
    (hf : SKIWeakStar f f') (ha : SKIWeakStar a a') : SKIWeakStar (.app f a) (.app f' a') :=
  (skiWeakStar_appL a hf).trans (skiWeakStar_appR f' ha)

private theorem skiParWeak_refl (e : SKITerm) : SKIParWeak e e := by
  induction e with
  | combS => exact .combS
  | combK => exact .combK
  | combI => exact .combI
  | var i => exact .var i
  | app _ _ ihf iha => exact .app ihf iha

private theorem skiWeakStep_to_par {e s : SKITerm} (h : SKIWeakStep e s) : SKIParWeak e s := by
  induction h with
  | stepI x => exact .stepI (skiParWeak_refl x)
  | stepK x y => exact .stepK (skiParWeak_refl x) (skiParWeak_refl y)
  | stepS x y z => exact .stepS (skiParWeak_refl x) (skiParWeak_refl y) (skiParWeak_refl z)
  | appL a _ ih => exact .app ih (skiParWeak_refl a)
  | appR f _ ih => exact .app (skiParWeak_refl f) ih

private theorem skiParWeak_to_star {e s : SKITerm} (h : SKIParWeak e s) : SKIWeakStar e s := by
  induction h with
  | combS => exact .refl
  | combK => exact .refl
  | combI => exact .refl
  | var _ => exact .refl
  | app _ _ ihf iha => exact skiWeakStar_app ihf iha
  | stepI _ ihx => exact .head (.stepI _) ihx
  | stepK _ _ ihx _ => exact .head (.stepK _ _) ihx
  | stepS _ _ _ ihx ihy ihz =>
    exact .head (.stepS _ _ _) (skiWeakStar_app (skiWeakStar_app ihx ihz) (skiWeakStar_app ihy ihz))

private theorem skiParWeak_takahashi {e s : SKITerm} (h : SKIParWeak e s) :
    SKIParWeak s (skiTakahashi e) := by
  induction h with
  | combS => exact .combS
  | combK => exact .combK
  | combI => exact .combI
  | var i => exact .var i
  | stepI _ ihx => exact ihx
  | stepK _ _ ihx _ => exact ihx
  | stepS _ _ _ ihx ihy ihz => exact .app (.app ihx ihz) (.app ihy ihz)
  | @app f f' a a' hf _ ihf iha =>
    cases f with
    | combS => exact .app ihf iha
    | combK => exact .app ihf iha
    | var _ => exact .app ihf iha
    | combI =>
      cases hf
      exact .stepI iha
    | app f₁ f₂ =>
      cases f₁ with
      | combS => exact .app ihf iha
      | combI => exact .app ihf iha
      | var _ => exact .app ihf iha
      | combK =>
        cases hf with
        | app hf₁ _ =>
          cases hf₁
          cases ihf with
          | app _ ihx => exact .stepK ihx iha
      | app g₁ g₂ =>
        cases g₁ with
        | combK => exact .app ihf iha
        | combI => exact .app ihf iha
        | var _ => exact .app ihf iha
        | app _ _ => exact .app ihf iha
        | combS =>
          cases hf with
          | app h12 _ =>
            cases h12 with
            | app hS _ =>
              cases hS
              cases ihf with
              | app ih12 ihy =>
                cases ih12 with
                | app _ ihx => exact .stepS ihx ihy iha

private theorem skiElimI_step {e₁ e₂ : SKITerm} (h : SKIWeakStep e₁ e₂) :
    SKIWeakStar (skiElimI e₁) (skiElimI e₂) := by
  induction h with
  | stepI x =>
    exact .head (.stepS .combK .combK (skiElimI x)) (.single (.stepK (skiElimI x) _))
  | stepK x y => exact .single (.stepK (skiElimI x) (skiElimI y))
  | stepS x y z => exact .single (.stepS (skiElimI x) (skiElimI y) (skiElimI z))
  | appL a _ ih => exact skiWeakStar_appL (skiElimI a) ih
  | appR f _ ih => exact skiWeakStar_appR (skiElimI f) ih

/-- **Confluence of `SKI` Weak Reduction and Derivability of `I = S K K`.** -/
theorem skiWeak_confluence_and_derivedI :
    (∀ {e s : SKITerm}, SKIParWeak e s → SKIParWeak s (skiTakahashi e)) ∧
      Relation.Diamond SKIParWeak ∧
      Relation.Confluent SKIWeakStep ∧
      Relation.ChurchRosser SKIWeakStep ∧
      ¬ SKIWeakConv .combS .combK ∧
      (∀ x : SKITerm, SKIWeakStar (.app skiDerivedI x) x) ∧
      (∀ e : SKITerm, skiIsIFree (skiElimI e) = true) ∧
      (∀ {e₁ e₂ : SKITerm}, SKIWeakStar e₁ e₂ → SKIWeakStar (skiElimI e₁) (skiElimI e₂)) := by
  have hDiam : Relation.Diamond SKIParWeak := fun {e _ _} h₁ h₂ =>
    ⟨skiTakahashi e, skiParWeak_takahashi h₁, skiParWeak_takahashi h₂⟩
  have hConf : Relation.Confluent SKIWeakStep :=
    confluent_of_diamond_sandwich hDiam (fun _ _ h => skiWeakStep_to_par h)
      (fun _ _ h => skiParWeak_to_star h)
  have hCR : Relation.ChurchRosser SKIWeakStep := hConf.to_churchRosser
  have hNotConv : ¬ SKIWeakConv .combS .combK := fun hconv => by
    have hnS : Relation.Normal SKIWeakStep .combS :=
      (Relation.normal_iff SKIWeakStep .combS).mpr fun _ h => by cases h
    have hnK : Relation.Normal SKIWeakStep .combK :=
      (Relation.normal_iff SKIWeakStep .combK).mpr fun _ h => by cases h
    cases Relation.ChurchRosser.normal_eq hCR hnS hnK hconv
  have hDerI : ∀ x : SKITerm, SKIWeakStar (.app skiDerivedI x) x := fun x =>
    .head (.stepS .combK .combK x) (.single (.stepK x _))
  have hIFree : ∀ e : SKITerm, skiIsIFree (skiElimI e) = true := by
    intro e
    induction e with
    | combS => rfl
    | combK => rfl
    | combI => rfl
    | var _ => rfl
    | app _ _ ih₁ ih₂ => simp only [skiElimI, skiIsIFree, ih₁, ih₂, Bool.and_self]
  have hElimStar : ∀ {e₁ e₂ : SKITerm},
      SKIWeakStar e₁ e₂ → SKIWeakStar (skiElimI e₁) (skiElimI e₂) :=
    fun h =>
      Relation.ReflTransGen.lift' (p := SKIWeakStep) skiElimI (fun _ _ hs => skiElimI_step hs) _ _ h
  exact ⟨skiParWeak_takahashi, hDiam, hConf, hCR, hNotConv, hDerI, hIFree, hElimStar⟩

/-- Computable Schönfinkel–Curry de Bruijn bracket abstraction binding `var 0`. -/
@[expose] def skiAbstract : SKITerm → SKITerm
  | .var 0 => .combI
  | .var (i + 1) => .app .combK (.var i)
  | .app e₁ e₂ => .app (.app .combS (skiAbstract e₁)) (skiAbstract e₂)
  | e => .app .combK e

/-- Computable translation from `LamTerm` to `SKITerm` via iterated `skiAbstract`. -/
@[expose] def lamToSKI : LamTerm → SKITerm
  | .bvar i => .var i
  | .lam body => skiAbstract (lamToSKI body)
  | .app f a => .app (lamToSKI f) (lamToSKI a)

/-- Computable translation from `SKITerm` to `LamTerm`. -/
@[expose] def skiToLam : SKITerm → LamTerm
  | .combS => .lam (.lam (.lam (.app (.app (.bvar 2) (.bvar 0)) (.app (.bvar 1) (.bvar 0)))))
  | .combK => .lam (.lam (.bvar 1))
  | .combI => .lam (.bvar 0)
  | .var i => .bvar i
  | .app f a => .app (skiToLam f) (skiToLam a)

/-- Bracket abstraction `skiAbstract e` is `k`-closed iff `e` is `(k + 1)`-closed. -/
theorem skiClosedAt_skiAbstract_iff (k : ℕ) (e : SKITerm) :
    skiClosedAt k (skiAbstract e) = true ↔ skiClosedAt (k + 1) e = true := by
  induction e with
  | combS => simp only [skiAbstract, skiClosedAt, Bool.and_self]
  | combK => simp only [skiAbstract, skiClosedAt, Bool.and_self]
  | combI => simp only [skiAbstract, skiClosedAt, Bool.and_self]
  | var i =>
    cases i with
    | zero => simp only [skiAbstract, skiClosedAt, Nat.zero_lt_succ, decide_true]
    | succ j =>
      simp only [skiAbstract, skiClosedAt, Bool.true_and, decide_eq_true_eq]
      omega
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [skiAbstract, skiClosedAt, Bool.true_and, Bool.and_eq_true, ih₁, ih₂]

/-- Bracket abstraction simulates de Bruijn substitution under `SKIWeakStar`. -/
theorem skiWeakStar_skiAbstract (e a : SKITerm) :
    SKIWeakStar (.app (skiAbstract e) a) (skiSubst 0 a e) := by
  induction e with
  | combS => exact .single (.stepK .combS a)
  | combK => exact .single (.stepK .combK a)
  | combI => exact .single (.stepK .combI a)
  | var i =>
    cases i with
    | zero => exact .single (.stepI a)
    | succ j => exact .single (.stepK (.var j) a)
  | app e₁ e₂ ih₁ ih₂ =>
    exact .head (.stepS (skiAbstract e₁) (skiAbstract e₂) a) (skiWeakStar_app ih₁ ih₂)

private theorem skiStar_abstract_app {u v a u' v' : SKITerm}
    (hu : SKIWeakStar (.app u a) u') (hv : SKIWeakStar (.app v a) v') :
    SKIWeakStar (.app (.app (.app .combS u) v) a) (.app u' v') :=
  .head (.stepS u v a) (skiWeakStar_app hu hv)

private theorem betaStar_skiToLam_S_two (u v : LamTerm) :
    BetaStar (.app (.app (skiToLam .combS) u) v)
      (.lam (.app (.app (lamShift 1 0 u) (.bvar 0)) (.app (lamShift 1 0 v) (.bvar 0)))) := by
  have h₁ : BetaStep (.app (.app (skiToLam .combS) u) v)
      (.app (.lam (.lam (.app (.app (lamShift 1 0 (lamShift 1 0 u)) (.bvar 0))
        (.app (.bvar 1) (.bvar 0))))) v) := .appL v (.beta _ _)
  have h₂ : BetaStep
      (.app (.lam (.lam (.app (.app (lamShift 1 0 (lamShift 1 0 u)) (.bvar 0))
        (.app (.bvar 1) (.bvar 0))))) v)
      (.lam (.app (.app (lamShift 1 0 u) (.bvar 0)) (.app (lamShift 1 0 v) (.bvar 0)))) := by
    have hb : BetaStep
        (.app (.lam (.lam (.app (.app (lamShift 1 0 (lamShift 1 0 u)) (.bvar 0))
          (.app (.bvar 1) (.bvar 0))))) v)
        (.lam (.app (.app (lamSubst 1 (lamShift 1 0 v) (lamShift 1 0 (lamShift 1 0 u))) (.bvar 0))
          (.app (lamShift 1 0 v) (.bvar 0)))) := .beta _ _
    have hsimp : lamSubst 1 (lamShift 1 0 v) (lamShift 1 0 (lamShift 1 0 u)) = lamShift 1 0 u := by
      rw [lamShift_lamShift u 1 1 0 0 (Nat.zero_le 0), lamSubst_lamShift_cancel]
    rw [hsimp] at hb
    exact hb
  exact .head h₁ (.single h₂)

private theorem skiToLam_step {e₁ e₂ : SKITerm} (h : SKIWeakStep e₁ e₂) :
    BetaStar (skiToLam e₁) (skiToLam e₂) := by
  induction h with
  | stepI x => exact .single (.beta _ _)
  | stepK x y =>
    have h₁ : BetaStep (skiToLam (.app (.app .combK x) y))
        (.app (.lam (lamShift 1 0 (skiToLam x))) (skiToLam y)) := .appL _ (.beta _ _)
    have h₂ : BetaStep (.app (.lam (lamShift 1 0 (skiToLam x))) (skiToLam y)) (skiToLam x) := by
      have hb : BetaStep (.app (.lam (lamShift 1 0 (skiToLam x))) (skiToLam y))
          (lamSubst 0 (skiToLam y) (lamShift 1 0 (skiToLam x))) := .beta _ _
      rwa [lamSubst_lamShift_cancel (skiToLam x) (skiToLam y) 0] at hb
    exact .head h₁ (.single h₂)
  | stepS x y z =>
    have h12 := betaStar_skiToLam_S_two (skiToLam x) (skiToLam y)
    have h₃ : BetaStep
        (.app (.lam (.app (.app (lamShift 1 0 (skiToLam x)) (.bvar 0))
          (.app (lamShift 1 0 (skiToLam y)) (.bvar 0)))) (skiToLam z))
        (.app (.app (skiToLam x) (skiToLam z)) (.app (skiToLam y) (skiToLam z))) := by
      have hb : BetaStep
          (.app (.lam (.app (.app (lamShift 1 0 (skiToLam x)) (.bvar 0))
            (.app (lamShift 1 0 (skiToLam y)) (.bvar 0)))) (skiToLam z))
          (.app (.app (lamSubst 0 (skiToLam z) (lamShift 1 0 (skiToLam x))) (skiToLam z))
            (.app (lamSubst 0 (skiToLam z) (lamShift 1 0 (skiToLam y))) (skiToLam z))) := .beta _ _
      rw [lamSubst_lamShift_cancel (skiToLam x) (skiToLam z) 0,
        lamSubst_lamShift_cancel (skiToLam y) (skiToLam z) 0] at hb
      exact hb
    exact (betaStar_appL (skiToLam z) h12).tail h₃
  | appL a _ ih => exact betaStar_appL (skiToLam a) ih
  | appR f _ ih => exact betaStar_appR (skiToLam f) ih

private theorem betaStep_app_lam_shift_bvar0 (u : LamTerm) :
    BetaStep (.app (.lam (lamShift 1 1 u)) (.bvar 0)) u := by
  have hb : BetaStep (.app (.lam (lamShift 1 1 u)) (.bvar 0))
      (lamSubst 0 (.bvar 0) (lamShift 1 1 u)) := .beta _ _
  rwa [lamSubst_bvar_lamShift_succ u 0] at hb

private theorem betaStar_skiToLam_skiAbstract (e : SKITerm) :
    BetaStar (skiToLam (skiAbstract e)) (.lam (skiToLam e)) := by
  induction e with
  | combS => exact .single (.beta _ _)
  | combK => exact .single (.beta _ _)
  | combI => exact .single (.beta _ _)
  | var i =>
    cases i with
    | zero => exact .refl
    | succ j => exact .single (.beta _ _)
  | app e₁ e₂ ih₁ ih₂ =>
    have hS : BetaStar (skiToLam (skiAbstract (.app e₁ e₂)))
        (.lam (.app (.app (lamShift 1 0 (skiToLam (skiAbstract e₁))) (.bvar 0))
          (.app (lamShift 1 0 (skiToLam (skiAbstract e₂))) (.bvar 0)))) :=
      betaStar_skiToLam_S_two (skiToLam (skiAbstract e₁)) (skiToLam (skiAbstract e₂))
    have h₁ : BetaStar (lamShift 1 0 (skiToLam (skiAbstract e₁)))
        (.lam (lamShift 1 1 (skiToLam e₁))) :=
      betaStar_lift (fun hs => betaStep_shift 1 0 hs) ih₁
    have h₂ : BetaStar (lamShift 1 0 (skiToLam (skiAbstract e₂)))
        (.lam (lamShift 1 1 (skiToLam e₂))) :=
      betaStar_lift (fun hs => betaStep_shift 1 0 hs) ih₂
    have hCong : BetaStar
        (.lam (.app (.app (lamShift 1 0 (skiToLam (skiAbstract e₁))) (.bvar 0))
          (.app (lamShift 1 0 (skiToLam (skiAbstract e₂))) (.bvar 0))))
        (.lam (.app (.app (.lam (lamShift 1 1 (skiToLam e₁))) (.bvar 0))
          (.app (.lam (lamShift 1 1 (skiToLam e₂))) (.bvar 0)))) :=
      betaStar_lift (fun hs => .lam hs)
        ((betaStar_lift (fun hs => .appL _ (.appL (.bvar 0) hs)) h₁).trans
          (betaStar_lift (fun hs => .appR _ (.appL (.bvar 0) hs)) h₂))
    have hRed : BetaStar
        (.lam (.app (.app (.lam (lamShift 1 1 (skiToLam e₁))) (.bvar 0))
          (.app (.lam (lamShift 1 1 (skiToLam e₂))) (.bvar 0))))
        (.lam (.app (skiToLam e₁) (skiToLam e₂))) :=
      Relation.ReflTransGen.trans
        (.single (.lam (.appL _ (betaStep_app_lam_shift_bvar0 (skiToLam e₁)))))
        (.single (.lam (.appR _ (betaStep_app_lam_shift_bvar0 (skiToLam e₂)))))
    exact (hS.trans hCong).trans hRed

/-- `lamToSKI` preserves and reflects `k`-closedness for every `k : ℕ`. -/
theorem lamClosedAt_iff_skiClosedAt_lamToSKI (k : ℕ) (t : LamTerm) :
    lamClosedAt k t = true ↔ skiClosedAt k (lamToSKI t) = true := by
  induction t generalizing k with
  | bvar i => rfl
  | lam body ih =>
    simp only [lamClosedAt, lamToSKI, skiClosedAt_skiAbstract_iff]
    exact ih (k + 1)
  | app f a ihf iha =>
    simp only [lamClosedAt, lamToSKI, skiClosedAt, Bool.and_eq_true, ihf k, iha k]

/-- `skiToLam` preserves and reflects `k`-closedness for every `k : ℕ`. -/
theorem skiClosedAt_iff_lamClosedAt_skiToLam (k : ℕ) (e : SKITerm) :
    skiClosedAt k e = true ↔ lamClosedAt k (skiToLam e) = true := by
  induction e generalizing k with
  | combS =>
    simp only [skiClosedAt, skiToLam, lamClosedAt, Bool.and_eq_true, decide_eq_true_eq, true_iff]
    omega
  | combK =>
    simp only [skiClosedAt, skiToLam, lamClosedAt, decide_eq_true_eq, true_iff]
    omega
  | combI =>
    simp only [skiClosedAt, skiToLam, lamClosedAt, decide_eq_true_eq, true_iff]
    omega
  | var i => rfl
  | app f a ihf iha =>
    simp only [skiClosedAt, skiToLam, lamClosedAt, Bool.and_eq_true, ihf k, iha k]

/-- `skiToLam` simulates multi-step weak `SKI` reduction under `BetaStar`. -/
theorem skiToLam_simulates_skiWeakStar {e₁ e₂ : SKITerm} (h : SKIWeakStar e₁ e₂) :
    BetaStar (skiToLam e₁) (skiToLam e₂) :=
  Relation.ReflTransGen.lift' (p := BetaStep) skiToLam (fun _ _ hs => skiToLam_step hs) _ _ h

/-- **Unconditional `λ → SKI → λ` Forward Reduction Round-Trip (`BetaStar`):** for every (open or
closed) `t : LamTerm`, `skiToLam (lamToSKI t)` reduces directly to `t` via `BetaStar`. -/
theorem skiToLam_lamToSKI_betaStar (t : LamTerm) :
    BetaStar (skiToLam (lamToSKI t)) t := by
  induction t with
  | bvar i => exact .refl
  | lam body ih =>
    exact (betaStar_skiToLam_skiAbstract (lamToSKI body)).trans
      (betaStar_lift (fun hs => .lam hs) ih)
  | app f a ihf iha =>
    exact (betaStar_lift (fun hs => .appL _ hs) ihf).trans
      (betaStar_lift (fun hs => .appR _ hs) iha)

/-- **Extensional `I`/`K`/`S` Reduction Laws for `lamToSKI ∘ skiToLam`.** -/
theorem lamToSKI_skiToLam_comb_laws :
    (∀ x : SKITerm, SKIWeakStar (.app (lamToSKI (skiToLam .combI)) x) x) ∧
    (∀ x y : SKITerm, SKIWeakStar (.app (.app (lamToSKI (skiToLam .combK)) x) y) x) ∧
    (∀ x y z : SKITerm,
      SKIWeakStar (.app (.app (.app (lamToSKI (skiToLam .combS)) x) y) z)
        (.app (.app x z) (.app y z))) := by
  have hLawK : ∀ x y : SKITerm, SKIWeakStar (.app (.app (lamToSKI (skiToLam .combK)) x) y) x := by
    intro x y
    exact (skiWeakStar_appL y (skiWeakStar_skiAbstract (skiAbstract (.var 1)) x)).tail (.stepK x y)
  have hLawS : ∀ x y z : SKITerm,
      SKIWeakStar (.app (.app (.app (lamToSKI (skiToLam .combS)) x) y) z)
        (.app (.app x z) (.app y z)) := by
    intro x y z
    let eS := SKITerm.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))
    have hStep1 : SKIWeakStar (.app (lamToSKI (skiToLam .combS)) x)
        (skiSubst 0 x (skiAbstract (skiAbstract eS))) :=
      skiWeakStar_skiAbstract (skiAbstract (skiAbstract eS)) x
    have hStep2 : SKIWeakStar (.app (skiSubst 0 x (skiAbstract (skiAbstract eS))) y)
        (.app (.app .combS (.app (.app .combS (.app .combK x)) .combI))
          (.app (.app .combS (.app .combK y)) .combI)) := by
      dsimp only [eS, skiAbstract, skiSubst]
      exact skiStar_abstract_app
        (skiStar_abstract_app
          (.single (.stepK .combS y))
          (skiStar_abstract_app
            (skiStar_abstract_app
              (.single (.stepK .combS y))
              (skiStar_abstract_app (.single (.stepK .combK y)) (.single (.stepK x y))))
            (.single (.stepK .combI y))))
        (skiStar_abstract_app
          (skiStar_abstract_app
            (.single (.stepK .combS y))
            (skiStar_abstract_app (.single (.stepK .combK y)) (.single (.stepI y))))
          (.single (.stepK .combI y)))
    have hStep3 : SKIWeakStar
        (.app (.app (.app .combS (.app (.app .combS (.app .combK x)) .combI))
          (.app (.app .combS (.app .combK y)) .combI)) z)
        (.app (.app x z) (.app y z)) :=
      skiStar_abstract_app
        (skiStar_abstract_app (.single (.stepK x z)) (.single (.stepI z)))
        (skiStar_abstract_app (.single (.stepK y z)) (.single (.stepI z)))
    exact (skiWeakStar_appL z ((skiWeakStar_appL y hStep1).trans hStep2)).trans hStep3
  exact ⟨fun x => .single (.stepI x), hLawK, hLawS⟩

/-! ### 4. W. W. Tait's (1967) strong normalization and Curry–Howard for `STLC` -/

/-- Simple types (implicational propositional formulas) over atomic types `atom p`. -/
inductive SimpleTy : Type where
  | atom : ℕ → SimpleTy
  | arr : SimpleTy → SimpleTy → SimpleTy
  deriving @[expose] DecidableEq, Repr

/-- Typing relation `Γ ⊢ t : τ` of simply typed de Bruijn lambda calculus (`STLC`). -/
inductive HasSimpleType : List SimpleTy → LamTerm → SimpleTy → Prop where
  | bvar {Γ : List SimpleTy} {i : ℕ} {τ : SimpleTy} :
      Γ[i]? = some τ → HasSimpleType Γ (.bvar i) τ
  | lam {Γ : List SimpleTy} {σ τ : SimpleTy} {body : LamTerm} :
      HasSimpleType (σ :: Γ) body τ → HasSimpleType Γ (.lam body) (.arr σ τ)
  | app {Γ : List SimpleTy} {σ τ : SimpleTy} {f a : LamTerm} :
      HasSimpleType Γ f (.arr σ τ) → HasSimpleType Γ a σ → HasSimpleType Γ (.app f a) τ

private theorem hasSimpleType_weakening {Γ₁ Γ₂ Δ : List SimpleTy} {t : LamTerm} {τ : SimpleTy}
    (ht : HasSimpleType (Γ₁ ++ Γ₂) t τ) :
    HasSimpleType (Γ₁ ++ Δ ++ Γ₂) (lamShift Δ.length Γ₁.length t) τ := by
  generalize hΓ : Γ₁ ++ Γ₂ = Γ at ht
  induction ht generalizing Γ₁ with
  | @bvar Γ i τ hi =>
    subst hΓ
    simp only [lamShift]
    by_cases hlt : i < Γ₁.length
    · simp only [hlt, ↓reduceIte]
      refine .bvar ?_
      rw [List.getElem?_append_left hlt] at hi
      rw [List.append_assoc, List.getElem?_append_left hlt]
      exact hi
    · simp only [hlt, ↓reduceIte]
      refine .bvar ?_
      have hge : Γ₁.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at hi
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      have hidx : i + Δ.length - Γ₁.length - Δ.length = i - Γ₁.length := by omega
      rw [hidx]
      exact hi
  | @lam Γ σ τ body _ ih =>
    subst hΓ
    exact .lam (ih (Γ₁ := σ :: Γ₁) rfl)
  | app _ _ ihf iha =>
    exact .app (ihf hΓ) (iha hΓ)

private theorem hasSimpleType_subst {Γ₁ Γ₂ : List SimpleTy} {t s : LamTerm} {σ τ : SimpleTy}
    (ht : HasSimpleType (Γ₁ ++ σ :: Γ₂) t τ) (hs : HasSimpleType (Γ₁ ++ Γ₂) s σ) :
    HasSimpleType (Γ₁ ++ Γ₂) (lamSubst Γ₁.length s t) τ := by
  generalize hΓ : Γ₁ ++ σ :: Γ₂ = Γ at ht
  induction ht generalizing Γ₁ s with
  | @bvar Γ i τ hi =>
    subst hΓ
    simp only [lamSubst]
    by_cases heq : i = Γ₁.length
    · subst heq
      simp only [↓reduceIte]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hs
    · simp only [heq, ↓reduceIte]
      by_cases hgt : Γ₁.length < i
      · simp only [hgt, ↓reduceIte]
        refine .bvar ?_
        rw [List.getElem?_append_right (by omega)] at hi
        rw [List.getElem?_append_right (by omega)]
        have hsub : i - Γ₁.length = (i - 1 - Γ₁.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hi
        exact hi
      · simp only [hgt, ↓reduceIte]
        refine .bvar ?_
        have hlt : i < Γ₁.length := by omega
        rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left hlt]
        exact hi
  | @lam Γ σ' τ body _ ih =>
    subst hΓ
    exact .lam (ih (Γ₁ := σ' :: Γ₁) (hasSimpleType_weakening (Γ₁ := []) (Δ := [σ']) hs) rfl)
  | app _ _ ihf iha =>
    exact .app (ihf hs hΓ) (iha hs hΓ)

private theorem hasSimpleType_betaStep {Γ : List SimpleTy} {t s : LamTerm} {τ : SimpleTy}
    (ht : HasSimpleType Γ t τ) (hstep : BetaStep t s) : HasSimpleType Γ s τ := by
  induction hstep generalizing Γ τ with
  | beta body arg =>
    cases ht with
    | app hf ha =>
      cases hf with
      | lam hbody => exact hasSimpleType_subst (Γ₁ := []) hbody ha
  | lam _ ih =>
    cases ht with
    | lam hbody => exact .lam (ih hbody)
  | appL _ _ ih =>
    cases ht with
    | app hf ha => exact .app (ih hf) ha
  | appR _ _ ih =>
    cases ht with
    | app hf ha => exact .app hf (ih ha)

/-- **Subject Reduction (Type Preservation) for `STLC`.** -/
theorem stlc_subject_reduction :
    (∀ {Γ : List SimpleTy} {t s : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ → BetaStep t s → HasSimpleType Γ s τ) ∧
    (∀ {Γ : List SimpleTy} {t s : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ → BetaStar t s → HasSimpleType Γ s τ) ∧
    (∀ {Γ : List SimpleTy} {t : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ → lamClosedAt Γ.length t = true) := by
  have hStar : ∀ {Γ : List SimpleTy} {t s : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ → BetaStar t s → HasSimpleType Γ s τ := by
    intro Γ t s τ ht hstar
    induction hstar with
    | refl => exact ht
    | tail _ hstep ih => exact hasSimpleType_betaStep ih hstep
  have hClosed : ∀ {Γ : List SimpleTy} {t : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ → lamClosedAt Γ.length t = true := by
    intro Γ t τ ht
    induction ht with
    | @bvar Γ i τ hi =>
      simp only [lamClosedAt, decide_eq_true_eq]
      exact (List.getElem?_eq_some_iff.mp hi).choose
    | lam _ ih => exact ih
    | app _ _ ihf iha => simp only [lamClosedAt, ihf, iha, Bool.and_self]
  exact ⟨hasSimpleType_betaStep, hStar, hClosed⟩

/-- W. W. Tait's (1967) logical-relations reducibility predicate indexed by simple types. -/
@[expose] def TaitReducible : SimpleTy → LamTerm → Prop
  | .atom _, t => Acc (fun s r => BetaStep r s) t
  | .arr σ τ, t => ∀ u : LamTerm, TaitReducible σ u → TaitReducible τ (.app t u)

private abbrev BetaSN (t : LamTerm) : Prop :=
  Acc (fun s r => BetaStep r s) t

private def IsNeutral : LamTerm → Prop
  | .lam _ => False
  | _ => True

private theorem betaSN_of_app_left {t u : LamTerm} (h : BetaSN (.app t u)) : BetaSN t := by
  generalize hw : LamTerm.app t u = w at h
  induction h generalizing t u with
  | intro _ _ ih =>
    subst hw
    exact .intro t (fun t' ht' => ih (.app t' u) (.appL u ht') rfl)

private theorem betaStep_lamSubst {k : ℕ} {u b b' : LamTerm} (h : BetaStep b b') :
    BetaStep (lamSubst k u b) (lamSubst k u b') := by
  induction h generalizing k u with
  | beta body arg =>
    simp only [lamSubst]
    rw [lamSubst_comp body arg u 0 k (Nat.zero_le k)]
    exact .beta _ _
  | lam _ ih => exact .lam (ih (k := k + 1) (u := lamShift 1 0 u))
  | appL _ _ ih => exact .appL _ (ih (k := k) (u := u))
  | appR _ _ ih => exact .appR _ (ih (k := k) (u := u))

private theorem betaSN_of_lamSubst {k : ℕ} {u b : LamTerm} (h : BetaSN (lamSubst k u b)) :
    BetaSN b := by
  generalize hw : lamSubst k u b = w at h
  induction h generalizing b with
  | intro _ _ ih =>
    subst hw
    exact .intro b (fun b' hb' => ih (lamSubst k u b') (betaStep_lamSubst hb') rfl)

private theorem tait_cr (τ : SimpleTy) :
    (∀ t : LamTerm, TaitReducible τ t → BetaSN t) ∧
    (∀ t t' : LamTerm, TaitReducible τ t → BetaStep t t' → TaitReducible τ t') ∧
    (∀ t : LamTerm, IsNeutral t → (∀ t' : LamTerm, BetaStep t t' → TaitReducible τ t') →
      TaitReducible τ t) := by
  induction τ with
  | atom _ =>
    exact ⟨fun _ h => h, fun _ _ h hstep => Acc.inv h hstep, fun _ _ h => .intro _ h⟩
  | arr σ τ ihσ ihτ =>
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hvar : TaitReducible σ (.bvar 0) :=
        ihσ.right.right (.bvar 0) trivial (fun _ h => by cases h)
      exact betaSN_of_app_left (ihτ.left _ (ht (.bvar 0) hvar))
    · intro t t' ht hstep u hu
      exact ihτ.right.left _ _ (ht u hu) (.appL u hstep)
    · intro t hneut hnext u hu
      have huSN : BetaSN u := ihσ.left u hu
      induction huSN with
      | intro u _ ihu =>
        refine ihτ.right.right (.app t u) trivial (fun w hw => ?_)
        cases hw with
        | beta => exact False.elim hneut
        | appL _ ht' => exact hnext _ ht' u hu
        | appR _ hu' => exact ihu _ hu' (ihσ.right.left _ _ hu hu')

private theorem tait_lam_intro {σ τ : SimpleTy} {b : LamTerm}
    (hsub : ∀ u : LamTerm, TaitReducible σ u → TaitReducible τ (lamSubst 0 u b)) :
    TaitReducible (.arr σ τ) (.lam b) := by
  have hvar : TaitReducible σ (.bvar 0) :=
    (tait_cr σ).right.right (.bvar 0) trivial (fun _ h => by cases h)
  have hbSN : BetaSN b := betaSN_of_lamSubst ((tait_cr τ).left _ (hsub (.bvar 0) hvar))
  induction hbSN with
  | intro b _ ihb =>
    intro u hu
    have huSN : BetaSN u := (tait_cr σ).left u hu
    induction huSN with
    | intro u _ ihu =>
      refine (tait_cr τ).right.right (.app (.lam b) u) trivial (fun w hw => ?_)
      cases hw with
      | beta => exact hsub u hu
      | appL _ hlam =>
        cases hlam with
        | lam hb' =>
          exact ihb _ hb'
            (fun v hv => (tait_cr τ).right.left _ _ (hsub v hv) (betaStep_lamSubst hb')) u hu
      | appR _ hu' =>
        exact ihu _ hu' ((tait_cr σ).right.left _ _ hu hu')

private def substLift (ρ : ℕ → LamTerm) : ℕ → LamTerm
  | 0 => .bvar 0
  | i + 1 => lamShift 1 0 (ρ i)

private def substCons (u : LamTerm) (ρ : ℕ → LamTerm) : ℕ → LamTerm
  | 0 => u
  | i + 1 => ρ i

private def lamSimSubst (ρ : ℕ → LamTerm) : LamTerm → LamTerm
  | .bvar i => ρ i
  | .lam b => .lam (lamSimSubst (substLift ρ) b)
  | .app f a => .app (lamSimSubst ρ f) (lamSimSubst ρ a)

private theorem lamSimSubst_congr {ρ₁ ρ₂ : ℕ → LamTerm} (h : ∀ i : ℕ, ρ₁ i = ρ₂ i)
    (t : LamTerm) : lamSimSubst ρ₁ t = lamSimSubst ρ₂ t := by
  induction t generalizing ρ₁ ρ₂ with
  | bvar i => exact h i
  | lam b ih =>
    refine congrArg LamTerm.lam (ih fun i => ?_)
    cases i with
    | zero => rfl
    | succ j => exact congrArg (lamShift 1 0) (h j)
  | app f a ihf iha =>
    simp only [lamSimSubst]
    rw [ihf h, iha h]

private theorem lamSimSubst_id (t : LamTerm) : lamSimSubst LamTerm.bvar t = t := by
  induction t with
  | bvar _ => rfl
  | lam b ih =>
    simp only [lamSimSubst]
    congr 1
    rw [lamSimSubst_congr (ρ₂ := LamTerm.bvar) (fun i => by cases i <;> rfl) b, ih]
  | app f a ihf iha =>
    simp only [lamSimSubst]
    rw [ihf, iha]

private theorem lamSubst_lamSimSubst (k : ℕ) (u : LamTerm) (ρ : ℕ → LamTerm) (t : LamTerm) :
    lamSubst k u (lamSimSubst ρ t) = lamSimSubst (fun i => lamSubst k u (ρ i)) t := by
  induction t generalizing k u ρ with
  | bvar _ => rfl
  | lam b ih =>
    simp only [lamSimSubst, lamSubst]
    congr 1
    rw [ih (k + 1) (lamShift 1 0 u) (substLift ρ)]
    refine lamSimSubst_congr (fun i => ?_) b
    cases i with
    | zero => rfl
    | succ j =>
      exact (lamShift_lamSubst_low (ρ j) u 1 0 k (Nat.zero_le k)).symm
  | app f a ihf iha =>
    simp only [lamSimSubst, lamSubst]
    rw [ihf k u ρ, iha k u ρ]

private theorem lamSubst_zero_lamSimSubst_lift (u : LamTerm) (ρ : ℕ → LamTerm) (b : LamTerm) :
    lamSubst 0 u (lamSimSubst (substLift ρ) b) = lamSimSubst (substCons u ρ) b := by
  rw [lamSubst_lamSimSubst]
  refine lamSimSubst_congr (fun i => ?_) b
  cases i with
  | zero => rfl
  | succ j => exact lamSubst_lamShift_cancel (ρ j) u 0

private theorem tait_fundamental {Γ : List SimpleTy} {t : LamTerm} {τ : SimpleTy}
    (ht : HasSimpleType Γ t τ) {ρ : ℕ → LamTerm}
    (hρ : ∀ (i : ℕ) (σ : SimpleTy), Γ[i]? = some σ → TaitReducible σ (ρ i)) :
    TaitReducible τ (lamSimSubst ρ t) := by
  induction ht generalizing ρ with
  | bvar hi => exact hρ _ _ hi
  | lam _ ih =>
    refine tait_lam_intro (fun u hu => ?_)
    rw [lamSubst_zero_lamSimSubst_lift]
    refine ih (fun i σ' hi => ?_)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hu
    | succ j => exact hρ j σ' hi
  | app _ _ ihf iha => exact ihf hρ _ (iha hρ)

/-- **W. W. Tait's (1967) Unconditional Strong Normalization Theorem for `STLC`.** -/
theorem tait_stlc_strong_normalization :
    (∀ {τ : SimpleTy} {t : LamTerm}, TaitReducible τ t → Acc (fun s r => BetaStep r s) t) ∧
    (∀ {Γ : List SimpleTy} {t : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ → Acc (fun s r => BetaStep r s) t) := by
  refine ⟨fun {τ} {t} h => (tait_cr τ).left t h, fun {Γ} {t} {τ} ht => ?_⟩
  have hred : TaitReducible τ (lamSimSubst LamTerm.bvar t) :=
    tait_fundamental ht
      (fun i σ _ => (tait_cr σ).right.right (.bvar i) trivial (fun _ h => by cases h))
  rw [lamSimSubst_id] at hred
  exact (tait_cr τ).left t hred

/-- Computable leftmost-outermost single-step `β`-reducer returning `none` iff normal. -/
@[expose] def betaStepLeftmost : LamTerm → Option LamTerm
  | .bvar _ => none
  | .lam body => (betaStepLeftmost body).map LamTerm.lam
  | .app (.lam body) a => some (lamSubst 0 a body)
  | .app f a =>
      match betaStepLeftmost f with
      | some f' => some (.app f' a)
      | none => (betaStepLeftmost a).map (LamTerm.app f)

private theorem betaStepLeftmost_sound (t s : LamTerm) (h : betaStepLeftmost t = some s) :
    BetaStep t s := by
  induction t generalizing s with
  | bvar _ => cases h
  | lam body ih =>
    simp only [betaStepLeftmost, Option.map_eq_some_iff] at h
    obtain ⟨b', hb', rfl⟩ := h
    exact .lam (ih b' hb')
  | app f a ihf iha =>
    cases f with
    | lam body =>
      simp only [betaStepLeftmost, Option.some.injEq] at h
      subst h
      exact .beta body a
    | bvar i =>
      simp only [betaStepLeftmost, Option.map_eq_some_iff] at h
      obtain ⟨a', ha', rfl⟩ := h
      exact .appR (.bvar i) (iha a' ha')
    | app f₁ f₂ =>
      simp only [betaStepLeftmost] at h
      cases hf : betaStepLeftmost (.app f₁ f₂) with
      | some f' =>
        rw [hf] at h
        simp only [Option.some.injEq] at h
        subst h
        exact .appL a (ihf f' hf)
      | none =>
        rw [hf] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨a', ha', rfl⟩ := h
        exact .appR (.app f₁ f₂) (iha a' ha')

private theorem betaStepLeftmost_eq_none_iff (t : LamTerm) :
    betaStepLeftmost t = none ↔ IsBetaNormal t := by
  constructor
  · induction t with
    | bvar _ =>
      intro _ s hs
      cases hs
    | lam body ih =>
      intro h s hs
      simp only [betaStepLeftmost, Option.map_eq_none_iff] at h
      cases hs with
      | lam hb => exact ih h _ hb
    | app f a ihf iha =>
      intro h s hs
      cases f with
      | lam body => cases h
      | bvar i =>
        simp only [betaStepLeftmost, Option.map_eq_none_iff] at h
        cases hs with
        | appL _ hf => cases hf
        | appR _ ha => exact iha h _ ha
      | app f₁ f₂ =>
        simp only [betaStepLeftmost] at h
        cases hf : betaStepLeftmost (.app f₁ f₂) with
        | some f' =>
          rw [hf] at h
          cases h
        | none =>
          rw [hf] at h
          simp only [Option.map_eq_none_iff] at h
          cases hs with
          | appL _ hstep => exact ihf hf _ hstep
          | appR _ hstep => exact iha h _ hstep
  · intro hn
    cases h : betaStepLeftmost t with
    | none => rfl
    | some s => exact False.elim (hn s (betaStepLeftmost_sound t s h))

private theorem exists_normalForm_of_betaSN {t : LamTerm} (hsn : BetaSN t) :
    ∃ nf : LamTerm, BetaStar t nf ∧ IsBetaNormal nf := by
  induction hsn with
  | intro x _ ih =>
    cases h : betaStepLeftmost x with
    | none => exact ⟨x, .refl, (betaStepLeftmost_eq_none_iff x).mp h⟩
    | some y =>
      have hstep : BetaStep x y := betaStepLeftmost_sound x y h
      obtain ⟨nf, hynf, hnf⟩ := ih y hstep
      exact ⟨nf, .head hstep hynf, hnf⟩

/-- **Unique Typed `β`-Normal Forms (`∃!`) and Untypability of `Ω`, `curryY`, and `turingTheta`.**
-/
theorem stlc_existsUnique_normalForm_and_untypable :
    (∀ (t s : LamTerm), betaStepLeftmost t = some s → BetaStep t s) ∧
    (∀ t : LamTerm, betaStepLeftmost t = none ↔ IsBetaNormal t) ∧
    (∀ {Γ : List SimpleTy} {t : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ →
      ∃! nf : LamTerm, BetaStar t nf ∧ IsBetaNormal nf ∧ HasSimpleType Γ nf τ) ∧
    (∀ (Γ : List SimpleTy) (τ : SimpleTy), ¬ HasSimpleType Γ lamOmega τ) ∧
    (∀ (Γ : List SimpleTy) (τ : SimpleTy), ¬ HasSimpleType Γ curryY τ) ∧
    (∀ (Γ : List SimpleTy) (τ : SimpleTy), ¬ HasSimpleType Γ turingTheta τ) := by
  have hUniq : ∀ {Γ : List SimpleTy} {t : LamTerm} {τ : SimpleTy},
      HasSimpleType Γ t τ →
      ∃! nf : LamTerm, BetaStar t nf ∧ IsBetaNormal nf ∧ HasSimpleType Γ nf τ := by
    intro Γ t τ ht
    obtain ⟨nf, hstar, hnf⟩ := exists_normalForm_of_betaSN (tait_stlc_strong_normalization.right ht)
    refine ⟨nf, ⟨hstar, hnf, stlc_subject_reduction.right.left ht hstar⟩, ?_⟩
    rintro nf' ⟨hstar', hnf', _⟩
    exact church_rosser_beta_confluence.right.right hnf' hnf
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.reflTransGen_le_eqvGen BetaStep _ _ hstar'))
        (Relation.reflTransGen_le_eqvGen BetaStep _ _ hstar))
  have hDiv := fixedPoint_combinators_and_omega_divergent.right.right.right.right.right.right
  refine ⟨betaStepLeftmost_sound, betaStepLeftmost_eq_none_iff, hUniq, ?_, ?_, ?_⟩
  · intro Γ τ ht
    obtain ⟨nf, hstar, hnf⟩ := exists_normalForm_of_betaSN (tait_stlc_strong_normalization.right ht)
    exact hDiv.left ⟨nf, hstar, hnf⟩
  · intro Γ τ ht
    obtain ⟨nf, hstar, hnf⟩ := exists_normalForm_of_betaSN (tait_stlc_strong_normalization.right ht)
    exact hDiv.right.left ⟨nf, hstar, hnf⟩
  · intro Γ τ ht
    obtain ⟨nf, hstar, hnf⟩ := exists_normalForm_of_betaSN (tait_stlc_strong_normalization.right ht)
    exact hDiv.right.right ⟨nf, hstar, hnf⟩

/-- Natural-deduction provability `Γ ⊢_IPC τ` for implicational intuitionistic logic. -/
inductive ImpIPCProvable : List SimpleTy → SimpleTy → Prop where
  | hyp {Γ : List SimpleTy} {τ : SimpleTy} : τ ∈ Γ → ImpIPCProvable Γ τ
  | impIntro {Γ : List SimpleTy} {σ τ : SimpleTy} :
      ImpIPCProvable (σ :: Γ) τ → ImpIPCProvable Γ (.arr σ τ)
  | impElim {Γ : List SimpleTy} {σ τ : SimpleTy} :
      ImpIPCProvable Γ (.arr σ τ) → ImpIPCProvable Γ σ → ImpIPCProvable Γ τ

/-- Hilbert-style `S`/`K` provability `Γ ⊢_H τ` for implicational intuitionistic logic. -/
inductive ImpHilbertProvable : List SimpleTy → SimpleTy → Prop where
  | hyp {Γ : List SimpleTy} {τ : SimpleTy} : τ ∈ Γ → ImpHilbertProvable Γ τ
  | axK (Γ : List SimpleTy) (φ ψ : SimpleTy) : ImpHilbertProvable Γ (.arr φ (.arr ψ φ))
  | axS (Γ : List SimpleTy) (φ ψ χ : SimpleTy) :
      ImpHilbertProvable Γ (.arr (.arr φ (.arr ψ χ)) (.arr (.arr φ ψ) (.arr φ χ)))
  | mp {Γ : List SimpleTy} {φ ψ : SimpleTy} :
      ImpHilbertProvable Γ (.arr φ ψ) → ImpHilbertProvable Γ φ → ImpHilbertProvable Γ ψ

/-- C. S. Peirce's classical implicational formula `((p → q) → p) → p`. -/
@[expose] def peirceTy (p q : ℕ) : SimpleTy :=
  .arr (.arr (.arr (.atom p) (.atom q)) (.atom p)) (.atom p)

private theorem impHilbert_deduction {Γ : List SimpleTy} {σ τ : SimpleTy}
    (h : ImpHilbertProvable (σ :: Γ) τ) : ImpHilbertProvable Γ (.arr σ τ) := by
  induction h with
  | hyp hmem =>
    rcases List.mem_cons.mp hmem with heq | hmem'
    · rw [heq]
      exact .mp (.mp (.axS Γ σ (.arr σ σ) σ) (.axK Γ σ (.arr σ σ))) (.axK Γ σ σ)
    · exact .mp (.axK Γ _ σ) (.hyp hmem')
  | axK φ ψ => exact .mp (.axK Γ _ σ) (.axK Γ φ ψ)
  | axS φ ψ χ => exact .mp (.axK Γ _ σ) (.axS Γ φ ψ χ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axS Γ σ _ _) ih₁) ih₂

private def kripkeVal (p : ℕ) : Bool → SimpleTy → Bool
  | w, .atom r => w && decide (r = p)
  | w, .arr σ τ =>
      (if kripkeVal p w σ then kripkeVal p w τ else true) &&
      (if w then true else if kripkeVal p true σ then kripkeVal p true τ else true)

private theorem kripkeVal_mono (p : ℕ) (φ : SimpleTy) (h : kripkeVal p false φ = true) :
    kripkeVal p true φ = true := by
  cases φ with
  | atom r => cases h
  | arr σ τ =>
    simp only [kripkeVal, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true] at h ⊢
    exact h.right

private theorem kripkeVal_sound {p : ℕ} {Γ : List SimpleTy} {τ : SimpleTy}
    (h : ImpIPCProvable Γ τ) :
    ∀ w : Bool, (∀ ψ ∈ Γ, kripkeVal p w ψ = true) → kripkeVal p w τ = true := by
  induction h with
  | hyp hmem => exact fun _ hΓ => hΓ _ hmem
  | impIntro _ ih =>
    intro w hΓ
    simp only [kripkeVal, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · split_ifs with hσ
      · exact ih w (fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hmem
          · exact hσ
          · exact hΓ ψ hmem)
      · rfl
    · cases w with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hσ
        · exact ih true (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | hmem
            · exact hσ
            · exact kripkeVal_mono p ψ (hΓ ψ hmem))
        · rfl
  | impElim _ _ ihf iha =>
    intro w hΓ
    have hf := ihf w hΓ
    have ha := iha w hΓ
    simp only [kripkeVal, ha, ↓reduceIte, Bool.and_eq_true] at hf
    exact hf.left

/-- **Curry–Howard Isomorphism (`iff`), Hilbert `S`/`K` Equivalence, and Peirce Non-Inhabitation.**
-/
theorem curry_howard_isomorphism_iff :
    (∀ (Γ : List SimpleTy) (τ : SimpleTy),
      (∃ t : LamTerm, HasSimpleType Γ t τ) ↔ ImpIPCProvable Γ τ) ∧
    (∀ (Γ : List SimpleTy) (τ : SimpleTy), ImpIPCProvable Γ τ ↔ ImpHilbertProvable Γ τ) ∧
    (∀ p q : ℕ, p ≠ q →
      ¬ ImpIPCProvable [] (peirceTy p q) ∧ ¬ ∃ t : LamTerm, HasSimpleType [] t (peirceTy p q)) ∧
    (∀ p : ℕ, ∃ t : LamTerm, HasSimpleType [] t (peirceTy p p)) := by
  have hCH : ∀ (Γ : List SimpleTy) (τ : SimpleTy),
      (∃ t : LamTerm, HasSimpleType Γ t τ) ↔ ImpIPCProvable Γ τ := by
    intro Γ τ
    constructor
    · rintro ⟨t, ht⟩
      induction ht with
      | bvar hi => exact .hyp (List.mem_of_getElem? hi)
      | lam _ ih => exact .impIntro ih
      | app _ _ ihf iha => exact .impElim ihf iha
    · intro hp
      induction hp with
      | hyp hmem =>
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
        exact ⟨.bvar i, .bvar hi⟩
      | impIntro _ ih =>
        obtain ⟨body, hbody⟩ := ih
        exact ⟨.lam body, .lam hbody⟩
      | impElim _ _ ihf iha =>
        obtain ⟨f, hf⟩ := ihf
        obtain ⟨a, ha⟩ := iha
        exact ⟨.app f a, .app hf ha⟩
  have hHilb : ∀ (Γ : List SimpleTy) (τ : SimpleTy),
      ImpIPCProvable Γ τ ↔ ImpHilbertProvable Γ τ := by
    intro Γ τ
    constructor
    · intro hp
      induction hp with
      | hyp hmem => exact .hyp hmem
      | impIntro _ ih => exact impHilbert_deduction ih
      | impElim _ _ ihf iha => exact .mp ihf iha
    · intro hh
      induction hh with
      | hyp hmem => exact .hyp hmem
      | axK _ _ =>
        exact .impIntro (.impIntro (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
      | axS _ _ _ =>
        refine .impIntro (.impIntro (.impIntro (.impElim
          (.impElim (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (.hyp List.mem_cons_self))
          (.impElim (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
            (.hyp List.mem_cons_self)))))
      | mp _ _ ihf iha => exact .impElim ihf iha
  have hPeirceNe : ∀ p q : ℕ, p ≠ q →
      ¬ ImpIPCProvable [] (peirceTy p q) ∧ ¬ ∃ t : LamTerm, HasSimpleType [] t (peirceTy p q) := by
    intro p q hpq
    have hnot : ¬ ImpIPCProvable [] (peirceTy p q) := by
      intro hprov
      have hv := kripkeVal_sound (p := p) hprov false (fun _ hmem => by cases hmem)
      have hqp : decide (q = p) = false := decide_eq_false (Ne.symm hpq)
      simp only [peirceTy, kripkeVal, decide_true, hqp, Bool.false_eq_true, ↓reduceIte,
        Bool.and_true, Bool.and_false] at hv
    exact ⟨hnot, fun h => hnot ((hCH [] (peirceTy p q)).mp h)⟩
  have hPeirceEq : ∀ p : ℕ, ∃ t : LamTerm, HasSimpleType [] t (peirceTy p p) := fun _ =>
    ⟨.lam (.app (.bvar 0) (.lam (.bvar 0))), .lam (.app (.bvar rfl) (.lam (.bvar rfl)))⟩
  exact ⟨hCH, hHilb, hPeirceNe, hPeirceEq⟩

end Cslib.Logic.ChurchRosserAndTaitSTLC
