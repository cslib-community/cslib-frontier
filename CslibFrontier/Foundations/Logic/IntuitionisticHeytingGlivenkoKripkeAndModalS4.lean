/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Intuitionistic Propositional Calculus, Heyting Completeness, Glivenko, Kripke FMP, and Modal S4

Strictly zero-`Real`, zero-`Complex`, zero-`TopologicalSpace`, and zero-`noncomputable`
formalization over `Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.Proposition.eval`
(`CslibFrontier.Logics.Propositional.Semantics`), and `Cslib.Logic.PL.Frege.IsProof`
(`CslibFrontier.Logics.Propositional.Frege`) of:

1. A. Heyting's (1930, exact locator not verified offline) intuitionistic propositional calculus
   (`IPCProvable`), classical propositional calculus via `Cslib.Logic.PL.Frege.IsProof`,
   deduction and weakening theorems, the computable Lindenbaum–Tarski `HeytingAlgebra` on
   `LindenbaumIPC Γ`, two-way Heyting-algebra completeness (`ipc_heyting_completeness_iff`,
   M. H. Stone 1937 / A. Tarski 1938), and Boolean/truth-table completeness of classical Frege
   derivability (`frege_boolean_completeness_iff`, `frege_bool_completeness_iff`);
2. V. Glivenko's (1929, exact locator not verified offline) double-negation theorems
   (`glivenko_double_negation_iff`, `glivenko_neg_iff`, `glivenko_falsum_iff`) and K. Gödel and
   G. Gentzen's (1933, exact locators not verified offline) negative translation
   (`godel_gentzen_negative_translation_iff`);
3. S. A. Kripke's (1963/1965, exact locators not verified offline) explicit bounded
   `< 2 ^ |ipcSubforms|` finite-poset-model completeness (`ipc_kripke_fmp_completeness_iff`),
   computable decidability (`ipcDecideBool`, `instDecidableIPCProvableNil`), unprovability of
   classical laws (LEM, DNE, Peirce, weak LEM) and M. Dummett's (1959, exact locator not verified
   offline) linearity law together with linear-frame validity (`ipcKripkeForces_dummett_of_linear`),
   root-gluing (`gluePosetKripkeRoot`), and K. Gödel (1932) and G. Gentzen's (1935, exact locators
   not verified offline) exact disjunction property (`ipc_disjunction_property_iff`);
4. Modal logic `S4` (`S4Provable`) explicit bounded `2 ^ |s4Subforms|` preorder-Kripke
   finite-model completeness (`s4_kripke_fmp_completeness_iff`), boxed disjunction property
   (`s4_boxed_disjunction_property_iff`), `S5`/`B` separation (`s4_not_provable_ax5`,
   `s4_not_provable_axB`), computable decidability (`s4DecideBool`, `instDecidableS4ProvableNil`),
   and K. Gödel (1933) and J. C. C. McKinsey and A. Tarski's (1948, exact locators not verified
   offline) faithful `IPC ↪ S4` box embedding (`godel_mckinsey_tarski_s4_embedding_iff`).

## Reuse and design notes

* Propositional syntax, algebraic/Boolean semantics, and classical Hilbert derivability reuse
  `Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.Proposition.eval`
  (`CslibFrontier.Logics.Propositional.Semantics`), and `Cslib.Logic.PL.Frege.IsProof`
  (`CslibFrontier.Logics.Propositional.Frege`) directly.
* Modal `S4Form` is kept as a lightweight monomorphic inductive type rather than reusing
  `Cslib.Logic.Modal.Proposition` (and the semantic modal cube `Cslib.Logics.Modal.Unimodal.Cube`),
  because `Cslib.Logic.Modal.Proposition` is parameterized via `PFunctor` and imports
  `noncomputable` definitions from `Cslib.Foundations.Logic.InferenceSystem.Defs`, whereas this
  module preserves strict computability (`0 noncomputable`) for `s4DecideBool` and
  `instDecidableS4ProvableNil`.
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace Cslib.Logic.IntuitionisticHeytingAndKripke

open Cslib.Logic.PL

universe u

/-! ### 1. IPC & classical Frege calculi, Heyting completeness, Glivenko, & Gödel–Gentzen -/

/-- Defined double negation `¬¬φ := (φ → ⊥) → ⊥` on `Cslib.Logic.PL.Proposition ℕ`. -/
@[expose] def ipcDneg (φ : Proposition ℕ) : Proposition ℕ :=
  φ.neg.neg

/-- Finite set of all subformulas of a `Proposition ℕ`. -/
@[expose] def ipcSubforms : Proposition ℕ → Finset (Proposition ℕ)
  | .atom p => {.atom p}
  | .falsum => {.falsum}
  | .and φ ψ => insert (.and φ ψ) (ipcSubforms φ ∪ ipcSubforms ψ)
  | .or φ ψ => insert (.or φ ψ) (ipcSubforms φ ∪ ipcSubforms ψ)
  | .imp φ ψ => insert (.imp φ ψ) (ipcSubforms φ ∪ ipcSubforms ψ)

/-- Finite set of propositional variable indices occurring in a `Proposition ℕ`. -/
@[expose] def ipcVars : Proposition ℕ → Finset ℕ
  | .atom p => {p}
  | .falsum => ∅
  | .and φ ψ => ipcVars φ ∪ ipcVars ψ
  | .or φ ψ => ipcVars φ ∪ ipcVars ψ
  | .imp φ ψ => ipcVars φ ∪ ipcVars ψ

/-- Every proposition belongs to its own subformula set `ipcSubforms φ`. -/
theorem mem_ipcSubforms_self (φ : Proposition ℕ) : φ ∈ ipcSubforms φ := by
  cases φ <;> simp only [ipcSubforms, Finset.mem_singleton, Finset.mem_insert, true_or]

/-- Every proposition has at least one subformula. -/
theorem one_le_card_ipcSubforms (φ : Proposition ℕ) : 1 ≤ (ipcSubforms φ).card :=
  Finset.one_le_card.mpr ⟨φ, mem_ipcSubforms_self φ⟩

private theorem ipcSubforms_subset_of_mem {φ ψ : Proposition ℕ} (h : ψ ∈ ipcSubforms φ) :
    ipcSubforms ψ ⊆ ipcSubforms φ := by
  induction φ with
  | atom _ =>
    simp only [ipcSubforms, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | falsum =>
    simp only [ipcSubforms, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | and _ _ iha ihb =>
    simp only [ipcSubforms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | or _ _ iha ihb =>
    simp only [ipcSubforms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | imp _ _ iha ihb =>
    simp only [ipcSubforms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- An atom `.atom p` lies in `ipcSubforms φ` iff `p ∈ ipcVars φ`. -/
theorem atom_mem_ipcSubforms_iff (φ : Proposition ℕ) (p : ℕ) :
    .atom p ∈ ipcSubforms φ ↔ p ∈ ipcVars φ := by
  induction φ with
  | atom _ =>
    simp only [ipcSubforms, ipcVars, Finset.mem_singleton, Proposition.atom.injEq]
  | falsum =>
    simp only [ipcSubforms, ipcVars, Finset.mem_singleton, Finset.notMem_empty, reduceCtorEq]
  | and _ _ iha ihb =>
    simp only [ipcSubforms, ipcVars, Finset.mem_insert, Finset.mem_union,
      reduceCtorEq, false_or, iha, ihb]
  | or _ _ iha ihb =>
    simp only [ipcSubforms, ipcVars, Finset.mem_insert, Finset.mem_union,
      reduceCtorEq, false_or, iha, ihb]
  | imp _ _ iha ihb =>
    simp only [ipcSubforms, ipcVars, Finset.mem_insert, Finset.mem_union,
      reduceCtorEq, false_or, iha, ihb]

private theorem ipcForm_children_mem {S : Finset (Proposition ℕ)}
    (hS : ∀ θ ∈ S, ipcSubforms θ ⊆ S) {a b : Proposition ℕ} :
    (.and a b ∈ S → a ∈ S ∧ b ∈ S) ∧
    (.or a b ∈ S → a ∈ S ∧ b ∈ S) ∧
    (.imp a b ∈ S → a ∈ S ∧ b ∈ S) := by
  have step : ∀ {c : Proposition ℕ}, c ∈ S →
      ipcSubforms c = insert c (ipcSubforms a ∪ ipcSubforms b) →
      a ∈ S ∧ b ∈ S := fun {c} hc heq => by
    have hsub := hS c hc
    rw [heq] at hsub
    exact ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_ipcSubforms_self a))),
      hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_ipcSubforms_self b)))⟩
  exact ⟨fun h => step h rfl, fun h => step h rfl, fun h => step h rfl⟩

/-- Conjunction subformula closure of `ipcSubforms`. -/
theorem mem_ipcSubforms_of_and {φ ψ χ : Proposition ℕ} (h : .and ψ χ ∈ ipcSubforms φ) :
    ψ ∈ ipcSubforms φ ∧ χ ∈ ipcSubforms φ :=
  (ipcForm_children_mem (S := ipcSubforms φ) (fun _ hm => ipcSubforms_subset_of_mem hm)).left h

/-- Disjunction subformula closure of `ipcSubforms`. -/
theorem mem_ipcSubforms_of_or {φ ψ χ : Proposition ℕ} (h : .or ψ χ ∈ ipcSubforms φ) :
    ψ ∈ ipcSubforms φ ∧ χ ∈ ipcSubforms φ :=
  (ipcForm_children_mem (S := ipcSubforms φ)
    (fun _ hm => ipcSubforms_subset_of_mem hm)).right.left h

/-- Implication subformula closure of `ipcSubforms`. -/
theorem mem_ipcSubforms_of_imp {φ ψ χ : Proposition ℕ} (h : .imp ψ χ ∈ ipcSubforms φ) :
    ψ ∈ ipcSubforms φ ∧ χ ∈ ipcSubforms φ :=
  (ipcForm_children_mem (S := ipcSubforms φ)
    (fun _ hm => ipcSubforms_subset_of_mem hm)).right.right h

/-- Hilbert-style derivability `Γ ⊢_IPC φ` for Heyting's intuitionistic propositional calculus on
`Cslib.Logic.PL.Proposition ℕ`. -/
inductive IPCProvable (Γ : List (Proposition ℕ)) : Proposition ℕ → Prop where
  /-- Assumption rule `φ ∈ Γ`. -/
  | ax {φ : Proposition ℕ} : φ ∈ Γ → IPCProvable Γ φ
  /-- Modus ponens. -/
  | mp {φ ψ : Proposition ℕ} : IPCProvable Γ (.imp φ ψ) → IPCProvable Γ φ → IPCProvable Γ ψ
  /-- Combinator `K : φ → ψ → φ`. -/
  | axK (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp φ (.imp ψ φ))
  /-- Combinator `S : (φ → ψ → χ) → (φ → ψ) → φ → χ`. -/
  | axS (φ ψ χ : Proposition ℕ) :
      IPCProvable Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Conjunction left elimination `(φ ∧ ψ) → φ`. -/
  | andElimL (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp (.and φ ψ) φ)
  /-- Conjunction right elimination `(φ ∧ ψ) → ψ`. -/
  | andElimR (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp (.and φ ψ) ψ)
  /-- Conjunction introduction `φ → ψ → (φ ∧ ψ)`. -/
  | andIntro (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp φ (.imp ψ (.and φ ψ)))
  /-- Disjunction left introduction `φ → (φ ∨ ψ)`. -/
  | orIntroL (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp φ (.or φ ψ))
  /-- Disjunction right introduction `ψ → (φ ∨ ψ)`. -/
  | orIntroR (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp ψ (.or φ ψ))
  /-- Disjunction elimination `(φ → χ) → (ψ → χ) → (φ ∨ ψ) → χ`. -/
  | orElim (φ ψ χ : Proposition ℕ) :
      IPCProvable Γ (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  /-- Principle of explosion `⊥ → φ`. -/
  | exFalso (φ : Proposition ℕ) : IPCProvable Γ (.imp .falsum φ)

/-! #### Shared abstract Hilbert infrastructure (IPC, CPC, and S4) -/

private inductive HilbertProv {α : Type} (imp : α → α → α) (Ax : α → Prop)
    (Γ : List α) : α → Prop where
  | ax {φ : α} : φ ∈ Γ → HilbertProv imp Ax Γ φ
  | mp {φ ψ : α} :
      HilbertProv imp Ax Γ (imp φ ψ) → HilbertProv imp Ax Γ φ → HilbertProv imp Ax Γ ψ
  | axK (φ ψ : α) : HilbertProv imp Ax Γ (imp φ (imp ψ φ))
  | axS (φ ψ χ : α) :
      HilbertProv imp Ax Γ (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  | extra {φ : α} : Ax φ → HilbertProv imp Ax Γ φ

private theorem hilbert_imp_self {α : Type} {imp : α → α → α} {Ax : α → Prop}
    (Γ : List α) (φ : α) : HilbertProv imp Ax Γ (imp φ φ) :=
  .mp (.mp (.axS φ (imp φ φ) φ) (.axK φ (imp φ φ))) (.axK φ φ)

private theorem hilbert_weaken {α : Type} {imp : α → α → α} {Ax : α → Prop}
    {Γ Δ : List α} {ψ : α} (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : HilbertProv imp Ax Γ ψ) :
    HilbertProv imp Ax Δ ψ := by
  induction h with
  | ax hm => exact .ax (hsub _ hm)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axK a b => exact .axK a b
  | axS a b c => exact .axS a b c
  | extra ha => exact .extra ha

private theorem hilbert_deduct_iff {α : Type} {imp : α → α → α} {Ax : α → Prop}
    (Γ : List α) (φ ψ : α) :
    HilbertProv imp Ax (φ :: Γ) ψ ↔ HilbertProv imp Ax Γ (imp φ ψ) := by
  constructor
  · intro h
    induction h with
    | ax hm =>
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact hilbert_imp_self Γ _
      · exact .mp (.axK _ φ) (.ax hmem)
    | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axS φ _ _) ih₁) ih₂
    | axK a b => exact .mp (.axK _ φ) (.axK a b)
    | axS a b c => exact .mp (.axK _ φ) (.axS a b c)
    | extra ha => exact .mp (.axK _ φ) (.extra ha)
  · intro h
    exact .mp (hilbert_weaken (fun _ hm => List.mem_cons_of_mem φ hm) h)
      (.ax List.mem_cons_self)

private theorem hilbert_cut {α : Type} {imp : α → α → α} {Ax : α → Prop}
    {Γ Δ : List α} {ψ : α} (hctx : ∀ θ ∈ Γ, HilbertProv imp Ax Δ θ)
    (h : HilbertProv imp Ax Γ ψ) : HilbertProv imp Ax Δ ψ := by
  induction h with
  | ax hm => exact hctx _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axK a b => exact .axK a b
  | axS a b c => exact .axS a b c
  | extra ha => exact .extra ha

private inductive IsIPCAx : Proposition ℕ → Prop where
  | andElimL (φ ψ) : IsIPCAx (.imp (.and φ ψ) φ)
  | andElimR (φ ψ) : IsIPCAx (.imp (.and φ ψ) ψ)
  | andIntro (φ ψ) : IsIPCAx (.imp φ (.imp ψ (.and φ ψ)))
  | orIntroL (φ ψ) : IsIPCAx (.imp φ (.or φ ψ))
  | orIntroR (φ ψ) : IsIPCAx (.imp ψ (.or φ ψ))
  | orElim (φ ψ χ) : IsIPCAx (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | exFalso (φ) : IsIPCAx (.imp .falsum φ)

private def IsCPCAx (φ : Proposition ℕ) : Prop :=
  IsIPCAx φ ∨ ∃ ψ : Proposition ℕ, φ = .imp (ipcDneg ψ) ψ

private theorem hilbert_map_ax {α : Type} {imp : α → α → α} {Ax₁ Ax₂ : α → Prop}
    {Γ : List α} {φ : α} (hmap : ∀ ψ, Ax₁ ψ → Ax₂ ψ)
    (h : HilbertProv imp Ax₁ Γ φ) : HilbertProv imp Ax₂ Γ φ := by
  induction h with
  | ax hm => exact .ax hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axK a b => exact .axK a b
  | axS a b c => exact .axS a b c
  | extra ha => exact .extra (hmap _ ha)

private theorem isIPCAx_to_ipc {Γ : List (Proposition ℕ)} {φ : Proposition ℕ} (h : IsIPCAx φ) :
    IPCProvable Γ φ := by
  cases h with
  | andElimL a b => exact .andElimL a b
  | andElimR a b => exact .andElimR a b
  | andIntro a b => exact .andIntro a b
  | orIntroL a b => exact .orIntroL a b
  | orIntroR a b => exact .orIntroR a b
  | orElim a b c => exact .orElim a b c
  | exFalso a => exact .exFalso a

private theorem frege_mp {Γ : List (Proposition ℕ)} {φ ψ : Proposition ℕ}
    (h₁ : ∃ L, Frege.IsProof Γ L ∧ Proposition.imp φ ψ ∈ L)
    (h₂ : ∃ L, Frege.IsProof Γ L ∧ φ ∈ L) :
    ∃ L, Frege.IsProof Γ L ∧ ψ ∈ L := by
  rcases h₁ with ⟨L₁, hL₁, hm₁⟩
  rcases h₂ with ⟨L₂, hL₂, hm₂⟩
  exact ⟨ψ :: (L₂ ++ L₁),
    (hL₁.append hL₂).mp (List.mem_append_left _ hm₂) (List.mem_append_right _ hm₁),
    List.mem_cons_self⟩

private theorem frege_exFalso (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    ∃ L, Frege.IsProof Γ L ∧ Proposition.imp .falsum φ ∈ L := by
  have h1 : Frege.IsProof (Γ ++ [.falsum]) [.falsum] :=
    Frege.IsProof.nil.hyp (by simp)
  have h2 : Frege.IsProof (Γ ++ [.falsum]) (Proposition.imp .falsum (ipcDneg φ) :: [.falsum]) :=
    h1.ax (Frege.IsAxiom.k .falsum φ.neg)
  have h3 : Frege.IsProof (Γ ++ [.falsum])
      (ipcDneg φ :: Proposition.imp .falsum (ipcDneg φ) :: [.falsum]) :=
    h2.mp (by simp) List.mem_cons_self
  have h4 : Frege.IsProof (Γ ++ [.falsum])
      (Proposition.imp (ipcDneg φ) φ :: ipcDneg φ ::
        Proposition.imp .falsum (ipcDneg φ) :: [.falsum]) :=
    h3.ax (Frege.IsAxiom.dne φ)
  have h5 : Frege.IsProof (Γ ++ [.falsum])
      (φ :: Proposition.imp (ipcDneg φ) φ :: ipcDneg φ ::
        Proposition.imp .falsum (ipcDneg φ) :: [.falsum]) :=
    h4.mp (by simp) List.mem_cons_self
  obtain ⟨L', g, hmem⟩ := h5.deduction (Frege.IsProof.nil (Γ := Γ))
  exact ⟨L', g.proof, hmem φ List.mem_cons_self⟩

private theorem isIPCAx_to_frege {Γ : List (Proposition ℕ)} {φ : Proposition ℕ} (h : IsIPCAx φ) :
    ∃ L, Frege.IsProof Γ L ∧ φ ∈ L := by
  cases h with
  | andElimL a b => exact ⟨_, Frege.IsProof.nil.ax (.andElimL a b), List.mem_cons_self⟩
  | andElimR a b => exact ⟨_, Frege.IsProof.nil.ax (.andElimR a b), List.mem_cons_self⟩
  | andIntro a b => exact ⟨_, Frege.IsProof.nil.ax (.andIntro a b), List.mem_cons_self⟩
  | orIntroL a b => exact ⟨_, Frege.IsProof.nil.ax (.orIntroL a b), List.mem_cons_self⟩
  | orIntroR a b => exact ⟨_, Frege.IsProof.nil.ax (.orIntroR a b), List.mem_cons_self⟩
  | orElim a b c => exact ⟨_, Frege.IsProof.nil.ax (.orElim a b c), List.mem_cons_self⟩
  | exFalso a => exact frege_exFalso Γ a

private theorem ipcProvable_iff_hilbert {Γ : List (Proposition ℕ)} {φ : Proposition ℕ} :
    IPCProvable Γ φ ↔ HilbertProv Proposition.imp IsIPCAx Γ φ := by
  constructor
  · intro h
    induction h with
    | ax hm => exact .ax hm
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axK a b => exact .axK a b
    | axS a b c => exact .axS a b c
    | andElimL a b => exact .extra (.andElimL a b)
    | andElimR a b => exact .extra (.andElimR a b)
    | andIntro a b => exact .extra (.andIntro a b)
    | orIntroL a b => exact .extra (.orIntroL a b)
    | orIntroR a b => exact .extra (.orIntroR a b)
    | orElim a b c => exact .extra (.orElim a b c)
    | exFalso a => exact .extra (.exFalso a)
  · intro h
    induction h with
    | ax hm => exact .ax hm
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axK a b => exact .axK a b
    | axS a b c => exact .axS a b c
    | extra ha => exact isIPCAx_to_ipc ha

private theorem frege_provable_iff_hilbert {Γ : List (Proposition ℕ)} {φ : Proposition ℕ} :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔ HilbertProv Proposition.imp IsCPCAx Γ φ := by
  constructor
  · rintro ⟨L, hL, hφ⟩
    have hall : ∀ ψ ∈ L, HilbertProv Proposition.imp IsCPCAx Γ ψ := by
      clear hφ
      induction hL with
      | nil => intro _ hm; cases hm
      | hyp _ hmem ih =>
        intro ψ hψ
        rcases List.mem_cons.mp hψ with rfl | htl
        · exact .ax hmem
        · exact ih ψ htl
      | ax _ hax ih =>
        intro ψ hψ
        rcases List.mem_cons.mp hψ with rfl | htl
        · cases hax with
          | k a b => exact .axK a b
          | s a b c => exact .axS a b c
          | dne a => exact .extra (.inr ⟨a, rfl⟩)
          | andElimL a b => exact .extra (.inl (.andElimL a b))
          | andElimR a b => exact .extra (.inl (.andElimR a b))
          | andIntro a b => exact .extra (.inl (.andIntro a b))
          | orIntroL a b => exact .extra (.inl (.orIntroL a b))
          | orIntroR a b => exact .extra (.inl (.orIntroR a b))
          | orElim a b c => exact .extra (.inl (.orElim a b c))
        · exact ih ψ htl
      | mp _ h1 h2 ih =>
        intro ψ hψ
        rcases List.mem_cons.mp hψ with rfl | htl
        · exact .mp (ih _ h2) (ih _ h1)
        · exact ih ψ htl
    exact hall φ hφ
  · intro h
    induction h with
    | ax hm => exact ⟨_, Frege.IsProof.nil.hyp hm, List.mem_cons_self⟩
    | mp _ _ ih₁ ih₂ => exact frege_mp ih₁ ih₂
    | axK a b => exact ⟨_, Frege.IsProof.nil.ax (.k a b), List.mem_cons_self⟩
    | axS a b c => exact ⟨_, Frege.IsProof.nil.ax (.s a b c), List.mem_cons_self⟩
    | extra ha =>
      rcases ha with hi | ⟨a, rfl⟩
      · exact isIPCAx_to_frege hi
      · exact ⟨_, Frege.IsProof.nil.ax (.dne a), List.mem_cons_self⟩

private theorem ipc_to_frege_direct {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (h : IPCProvable Γ φ) : ∃ L, Frege.IsProof Γ L ∧ φ ∈ L :=
  frege_provable_iff_hilbert.mpr (hilbert_map_ax (fun _ ha => Or.inl ha)
    (ipcProvable_iff_hilbert.mp h))

/-- Deduction theorem for `IPCProvable`. -/
theorem ipc_deduction_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    IPCProvable (φ :: Γ) ψ ↔ IPCProvable Γ (.imp φ ψ) := by
  rw [ipcProvable_iff_hilbert, ipcProvable_iff_hilbert]
  exact hilbert_deduct_iff Γ φ ψ

/-- Context weakening for `IPCProvable`. -/
theorem ipc_weaken {Γ Δ : List (Proposition ℕ)} {ψ : Proposition ℕ}
    (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : IPCProvable Γ ψ) : IPCProvable Δ ψ :=
  ipcProvable_iff_hilbert.mpr (hilbert_weaken hsub (ipcProvable_iff_hilbert.mp h))

/-- Deduction theorem for classical `Frege.IsProof` derivability. -/
theorem frege_deduction_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    (∃ L, Frege.IsProof (φ :: Γ) L ∧ ψ ∈ L) ↔
      (∃ L, Frege.IsProof Γ L ∧ Proposition.imp φ ψ ∈ L) := by
  rw [frege_provable_iff_hilbert, frege_provable_iff_hilbert]
  exact hilbert_deduct_iff Γ φ ψ

/-- Context weakening for classical `Frege.IsProof` derivability. -/
theorem frege_weaken {Γ Δ : List (Proposition ℕ)} {ψ : Proposition ℕ}
    (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : ∃ L, Frege.IsProof Γ L ∧ ψ ∈ L) :
    ∃ L, Frege.IsProof Δ L ∧ ψ ∈ L :=
  frege_provable_iff_hilbert.mpr (hilbert_weaken hsub (frege_provable_iff_hilbert.mp h))

private theorem ipc_imp_self (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    IPCProvable Γ (.imp φ φ) :=
  ipcProvable_iff_hilbert.mpr (hilbert_imp_self Γ φ)

private theorem ipc_deduct_mp {Γ : List (Proposition ℕ)} {φ ψ : Proposition ℕ} :
    IPCProvable (φ :: Γ) ψ → IPCProvable Γ (.imp φ ψ) :=
  (ipc_deduction_iff Γ φ ψ).mp

private theorem frege_deduct_mp {Γ : List (Proposition ℕ)} {φ ψ : Proposition ℕ} :
    (∃ L, Frege.IsProof (φ :: Γ) L ∧ ψ ∈ L) →
      ∃ L, Frege.IsProof Γ L ∧ Proposition.imp φ ψ ∈ L :=
  (frege_deduction_iff Γ φ ψ).mp

private theorem frege_cut {Γ Δ : List (Proposition ℕ)} {ψ : Proposition ℕ}
    (hctx : ∀ θ ∈ Γ, ∃ L, Frege.IsProof Δ L ∧ θ ∈ L)
    (h : ∃ L, Frege.IsProof Γ L ∧ ψ ∈ L) : ∃ L, Frege.IsProof Δ L ∧ ψ ∈ L :=
  frege_provable_iff_hilbert.mpr
    (hilbert_cut (fun θ hm => frege_provable_iff_hilbert.mp (hctx θ hm))
      (frege_provable_iff_hilbert.mp h))

private theorem ipc_imp_trans {Γ : List (Proposition ℕ)} {φ ψ χ : Proposition ℕ}
    (h₁ : IPCProvable Γ (.imp φ ψ)) (h₂ : IPCProvable Γ (.imp ψ χ)) :
    IPCProvable Γ (.imp φ χ) := by
  apply ipc_deduct_mp
  have hφ : IPCProvable (φ :: Γ) φ := .ax List.mem_cons_self
  have hψ : IPCProvable (φ :: Γ) ψ :=
    .mp (ipc_weaken (fun _ hm => List.mem_cons_of_mem _ hm) h₁) hφ
  exact .mp (ipc_weaken (fun _ hm => List.mem_cons_of_mem _ hm) h₂) hψ

/-- Provable bi-implication equivalence relation on `Proposition ℕ` over a context `Γ`. -/
def ipcEquivSetoid (Γ : List (Proposition ℕ)) : Setoid (Proposition ℕ) where
  r φ ψ := IPCProvable Γ (.imp φ ψ) ∧ IPCProvable Γ (.imp ψ φ)
  iseqv :=
    { refl := fun φ => ⟨ipc_imp_self Γ φ, ipc_imp_self Γ φ⟩
      symm := fun h => ⟨h.right, h.left⟩
      trans := fun h₁ h₂ => ⟨ipc_imp_trans h₁.left h₂.left, ipc_imp_trans h₂.right h₁.right⟩ }

/-- Specification of the equivalence relation of `ipcEquivSetoid Γ`. -/
theorem ipcEquivSetoid_r_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    (ipcEquivSetoid Γ).r φ ψ ↔ IPCProvable Γ (.imp φ ψ) ∧ IPCProvable Γ (.imp ψ φ) :=
  Iff.rfl

/-- Computable Lindenbaum–Tarski quotient algebra of `IPC` over a context `Γ`. -/
abbrev LindenbaumIPC (Γ : List (Proposition ℕ)) : Type :=
  Quotient (ipcEquivSetoid Γ)

private theorem ipc_and_congr {Γ : List (Proposition ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : Proposition ℕ}
    (h₁ : IPCProvable Γ (.imp φ₁ φ₂)) (h₂ : IPCProvable Γ (.imp ψ₁ ψ₂)) :
    IPCProvable Γ (.imp (.and φ₁ ψ₁) (.and φ₂ ψ₂)) := by
  apply ipc_deduct_mp
  have hw : ∀ {θ}, IPCProvable Γ θ → IPCProvable (.and φ₁ ψ₁ :: Γ) θ :=
    ipc_weaken (fun _ hm => List.mem_cons_of_mem _ hm)
  have hand : IPCProvable (.and φ₁ ψ₁ :: Γ) (.and φ₁ ψ₁) := .ax List.mem_cons_self
  have hφ₂ := IPCProvable.mp (hw h₁) (.mp (.andElimL φ₁ ψ₁) hand)
  have hψ₂ := IPCProvable.mp (hw h₂) (.mp (.andElimR φ₁ ψ₁) hand)
  exact .mp (.mp (.andIntro φ₂ ψ₂) hφ₂) hψ₂

private theorem ipc_or_congr {Γ : List (Proposition ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : Proposition ℕ}
    (h₁ : IPCProvable Γ (.imp φ₁ φ₂)) (h₂ : IPCProvable Γ (.imp ψ₁ ψ₂)) :
    IPCProvable Γ (.imp (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  .mp (.mp (.orElim φ₁ ψ₁ (.or φ₂ ψ₂))
    (ipc_imp_trans h₁ (.orIntroL φ₂ ψ₂)))
    (ipc_imp_trans h₂ (.orIntroR φ₂ ψ₂))

private theorem ipc_imp_congr {Γ : List (Proposition ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : Proposition ℕ}
    (h₁ : IPCProvable Γ (.imp φ₂ φ₁)) (h₂ : IPCProvable Γ (.imp ψ₁ ψ₂)) :
    IPCProvable Γ (.imp (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) := by
  apply ipc_deduct_mp
  apply ipc_deduct_mp
  have hw : ∀ {θ}, IPCProvable Γ θ → IPCProvable (φ₂ :: .imp φ₁ ψ₁ :: Γ) θ :=
    ipc_weaken (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have hφ₂ : IPCProvable (φ₂ :: .imp φ₁ ψ₁ :: Γ) φ₂ := .ax List.mem_cons_self
  have hf : IPCProvable (φ₂ :: .imp φ₁ ψ₁ :: Γ) (.imp φ₁ ψ₁) :=
    .ax (List.mem_cons_of_mem _ List.mem_cons_self)
  exact .mp (hw h₂) (.mp hf (.mp (hw h₁) hφ₂))

private theorem ipc_curry_iff {Γ : List (Proposition ℕ)} {φ ψ χ : Proposition ℕ} :
    IPCProvable Γ (.imp φ (.imp ψ χ)) ↔ IPCProvable Γ (.imp (.and φ ψ) χ) := by
  constructor
  · intro h
    apply ipc_deduct_mp
    have hw := ipc_weaken (fun _ hm => List.mem_cons_of_mem (.and φ ψ) hm) h
    have hand : IPCProvable (.and φ ψ :: Γ) (.and φ ψ) := .ax List.mem_cons_self
    exact .mp (.mp hw (.mp (.andElimL φ ψ) hand)) (.mp (.andElimR φ ψ) hand)
  · intro h
    apply ipc_deduct_mp
    apply ipc_deduct_mp
    have hw := ipc_weaken (fun _ hm => List.mem_cons_of_mem ψ (List.mem_cons_of_mem φ hm)) h
    have hψ : IPCProvable (ψ :: φ :: Γ) ψ := .ax List.mem_cons_self
    have hφ : IPCProvable (ψ :: φ :: Γ) φ := .ax (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .mp hw (.mp (.mp (.andIntro φ ψ) hφ) hψ)

/-- Computable `HeytingAlgebra` instance on `LindenbaumIPC Γ`. -/
instance instHeytingAlgebraLindenbaumIPC (Γ : List (Proposition ℕ)) :
    HeytingAlgebra (LindenbaumIPC Γ) where
  le := Quotient.lift₂ (fun φ ψ => IPCProvable Γ (.imp φ ψ)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    exact propext ⟨fun h => ipc_imp_trans ha.right (ipc_imp_trans h hb.left),
      fun h => ipc_imp_trans ha.left (ipc_imp_trans h hb.right)⟩)
  le_refl := fun x => by
    induction x using Quotient.ind with
    | _ φ => exact ipc_imp_self Γ φ
  le_trans := fun x y z => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ =>
        induction z using Quotient.ind with
        | _ χ => exact fun h₁ h₂ => ipc_imp_trans h₁ h₂
  le_antisymm := fun x y => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ => exact fun h₁ h₂ => Quotient.sound ⟨h₁, h₂⟩
  sup := Quotient.map₂ Proposition.or (by
    intro a₁ a₂ ha b₁ b₂ hb
    exact ⟨ipc_or_congr ha.left hb.left, ipc_or_congr ha.right hb.right⟩)
  le_sup_left := fun x y => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ => exact .orIntroL φ ψ
  le_sup_right := fun x y => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ => exact .orIntroR φ ψ
  sup_le := fun x y z => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ =>
        induction z using Quotient.ind with
        | _ χ => exact fun h₁ h₂ => .mp (.mp (.orElim φ ψ χ) h₁) h₂
  inf := Quotient.map₂ Proposition.and (by
    intro a₁ a₂ ha b₁ b₂ hb
    exact ⟨ipc_and_congr ha.left hb.left, ipc_and_congr ha.right hb.right⟩)
  inf_le_left := fun x y => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ => exact .andElimL φ ψ
  inf_le_right := fun x y => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ => exact .andElimR φ ψ
  le_inf := fun x y z => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ =>
        induction z using Quotient.ind with
        | _ χ =>
          intro h₁ h₂
          apply ipc_deduct_mp
          have hw : ∀ {θ}, IPCProvable Γ θ → IPCProvable (φ :: Γ) θ :=
            ipc_weaken (fun _ hm => List.mem_cons_of_mem _ hm)
          have hφ : IPCProvable (φ :: Γ) φ := .ax List.mem_cons_self
          exact .mp (.mp (.andIntro ψ χ) (.mp (hw h₁) hφ)) (.mp (hw h₂) hφ)
  top := Quotient.mk (ipcEquivSetoid Γ) Proposition.verum
  le_top := fun x => by
    induction x using Quotient.ind with
    | _ φ => exact .mp (.axK Proposition.verum φ) (ipc_imp_self Γ .falsum)
  bot := Quotient.mk (ipcEquivSetoid Γ) Proposition.falsum
  bot_le := fun x => by
    induction x using Quotient.ind with
    | _ φ => exact .exFalso φ
  himp := Quotient.map₂ Proposition.imp (by
    intro a₁ a₂ ha b₁ b₂ hb
    exact ⟨ipc_imp_congr ha.right hb.left, ipc_imp_congr ha.left hb.right⟩)
  le_himp_iff := fun x y z => by
    induction x using Quotient.ind with
    | _ φ =>
      induction y using Quotient.ind with
      | _ ψ =>
        induction z using Quotient.ind with
        | _ χ => exact ipc_curry_iff
  compl := Quotient.map Proposition.neg (by
    intro a₁ a₂ ha
    exact ⟨ipc_imp_congr ha.right (ipc_imp_self Γ .falsum),
      ipc_imp_congr ha.left (ipc_imp_self Γ .falsum)⟩)
  himp_bot := fun x => by
    induction x using Quotient.ind with
    | _ _ => rfl

/-- Order characterization of `LindenbaumIPC Γ`: `[φ] ≤ [ψ]` iff `Γ ⊢_IPC φ → ψ`. -/
theorem lindenbaumIPC_mk_le_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    (Quotient.mk (ipcEquivSetoid Γ) φ : LindenbaumIPC Γ) ≤
      Quotient.mk (ipcEquivSetoid Γ) ψ ↔ IPCProvable Γ (.imp φ ψ) :=
  Iff.rfl

/-- Canonical valuation of `φ` in `LindenbaumIPC Γ` equals its equivalence class `[φ]`. -/
theorem lindenbaumIPC_eval_eq_mk (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    Proposition.eval (fun p => (Quotient.mk (ipcEquivSetoid Γ) (.atom p) : LindenbaumIPC Γ)) φ =
      Quotient.mk (ipcEquivSetoid Γ) φ := by
  induction φ with
  | atom _ => rfl
  | falsum => rfl
  | and a b iha ihb =>
    change Proposition.eval _ a ⊓ Proposition.eval _ b = _
    rw [iha, ihb]
    rfl
  | or a b iha ihb =>
    change Proposition.eval _ a ⊔ Proposition.eval _ b = _
    rw [iha, ihb]
    rfl
  | imp a b iha ihb =>
    change Proposition.eval _ a ⇨ Proposition.eval _ b = _
    rw [iha, ihb]
    rfl

/-- Top-element characterization of `LindenbaumIPC Γ`: `[φ] = ⊤` iff `Γ ⊢_IPC φ`. -/
theorem lindenbaumIPC_mk_eq_top_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (Quotient.mk (ipcEquivSetoid Γ) φ : LindenbaumIPC Γ) = ⊤ ↔ IPCProvable Γ φ := by
  constructor
  · intro h
    have htop : (⊤ : LindenbaumIPC Γ) ≤ Quotient.mk (ipcEquivSetoid Γ) φ := by
      rw [h]
    exact .mp htop (ipc_imp_self Γ .falsum)
  · intro h
    apply le_antisymm le_top
    exact .mp (.axK φ Proposition.verum) h

private theorem heyting_axK_eq_top {H : Type u} [HeytingAlgebra H] (a b : H) :
    a ⇨ (b ⇨ a) = ⊤ := by
  rw [himp_eq_top_iff, le_himp_iff]
  exact inf_le_left

private theorem heyting_axS_eq_top {H : Type u} [HeytingAlgebra H] (a b c : H) :
    (a ⇨ (b ⇨ c)) ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = ⊤ := by
  rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
  have h1 : (a ⇨ (b ⇨ c)) ⊓ (a ⇨ b) ⊓ a ≤ (a ⇨ (b ⇨ c)) ⊓ a :=
    inf_le_inf_right a inf_le_left
  have h2 : (a ⇨ (b ⇨ c)) ⊓ (a ⇨ b) ⊓ a ≤ (a ⇨ b) ⊓ a :=
    inf_le_inf_right a inf_le_right
  have hbc : (a ⇨ (b ⇨ c)) ⊓ (a ⇨ b) ⊓ a ≤ b ⇨ c :=
    h1.trans (by rw [inf_comm]; exact inf_himp_le)
  have hb : (a ⇨ (b ⇨ c)) ⊓ (a ⇨ b) ⊓ a ≤ b :=
    h2.trans (by rw [inf_comm]; exact inf_himp_le)
  exact (le_inf hb hbc).trans inf_himp_le

private theorem heyting_orElim_eq_top {H : Type u} [HeytingAlgebra H] (a b c : H) :
    (a ⇨ c) ⇨ ((b ⇨ c) ⇨ ((a ⊔ b) ⇨ c)) = ⊤ := by
  rw [himp_eq_top_iff, le_himp_iff, le_himp_iff, inf_sup_left]
  refine sup_le ?_ ?_
  · exact (inf_le_inf_right a inf_le_left).trans (by rw [inf_comm]; exact inf_himp_le)
  · exact (inf_le_inf_right b inf_le_right).trans (by rw [inf_comm]; exact inf_himp_le)

private theorem heyting_ipc_ax_eq_top {H : Type u} [HeytingAlgebra H] (v : ℕ → H)
    {φ : Proposition ℕ} (ha : IsIPCAx φ) : Proposition.eval v φ = ⊤ := by
  cases ha with
  | andElimL _ _ => exact himp_eq_top_iff.mpr inf_le_left
  | andElimR _ _ => exact himp_eq_top_iff.mpr inf_le_right
  | andIntro a b =>
    change Proposition.eval v a ⇨ (Proposition.eval v b ⇨
      (Proposition.eval v a ⊓ Proposition.eval v b)) = ⊤
    rw [himp_eq_top_iff, le_himp_iff]
  | orIntroL _ _ => exact himp_eq_top_iff.mpr le_sup_left
  | orIntroR _ _ => exact himp_eq_top_iff.mpr le_sup_right
  | orElim _ _ _ => exact heyting_orElim_eq_top _ _ _
  | exFalso _ => exact himp_eq_top_iff.mpr bot_le

/-- Soundness of `IPCProvable` in every `HeytingAlgebra`. -/
theorem ipc_heyting_soundness {H : Type u} [HeytingAlgebra H] {Γ : List (Proposition ℕ)}
    {φ : Proposition ℕ} (hprov : IPCProvable Γ φ) (v : ℕ → H)
    (hΓ : ∀ ψ ∈ Γ, Proposition.eval v ψ = ⊤) :
    Proposition.eval v φ = ⊤ := by
  rw [ipcProvable_iff_hilbert] at hprov
  induction hprov with
  | ax hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ =>
    have hle : Proposition.eval v _ ≤ Proposition.eval v _ := himp_eq_top_iff.mp ih₁
    rw [ih₂] at hle
    exact top_unique hle
  | axK _ _ => exact heyting_axK_eq_top _ _
  | axS _ _ _ => exact heyting_axS_eq_top _ _ _
  | extra ha => exact heyting_ipc_ax_eq_top v ha

/-- Heyting-algebra soundness and Lindenbaum–Tarski completeness of `IPC` (M. H. Stone 1937 /
A. Tarski 1938, `iff`, exact locators not verified offline). -/
theorem ipc_heyting_completeness_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    IPCProvable Γ φ ↔
      ∀ (H : Type) [HeytingAlgebra H] (v : ℕ → H),
        (∀ ψ ∈ Γ, Proposition.eval v ψ = ⊤) → Proposition.eval v φ = ⊤ := by
  constructor
  · intro h H _ v hΓ
    exact ipc_heyting_soundness h v hΓ
  · intro h
    have htop := h (LindenbaumIPC Γ)
      (fun p => Quotient.mk (ipcEquivSetoid Γ) (.atom p)) (fun ψ hψ => by
        rw [lindenbaumIPC_eval_eq_mk Γ ψ, lindenbaumIPC_mk_eq_top_iff Γ ψ]
        exact .ax hψ)
    rw [lindenbaumIPC_eval_eq_mk Γ φ, lindenbaumIPC_mk_eq_top_iff Γ φ] at htop
    exact htop

/-! #### Finite signed-partition extension lemma (shared by CPC and S4 completeness, zero Zorn) -/

private theorem exists_consistent_signed_partition {α : Type} [DecidableEq α]
    (neg : α → α) (Prov : List α → α → Prop) (bot : α)
    (hweak : ∀ {Γ Δ : List α} {χ : α}, (∀ θ ∈ Γ, θ ∈ Δ) → Prov Γ χ → Prov Δ χ)
    (hsplit : ∀ {Γ : List α} {ψ : α}, Prov (ψ :: Γ) bot → Prov (neg ψ :: Γ) bot → Prov Γ bot)
    (S : Finset α) :
    ∀ (A B : Finset α), A ⊆ S → B ⊆ S → Disjoint A B →
      ¬ Prov (A.toList ++ B.toList.map neg) bot →
      ∃ Δ : Finset α, Δ ⊆ S ∧ A ⊆ Δ ∧ Disjoint Δ B ∧
        ¬ Prov (Δ.toList ++ (S \ Δ).toList.map neg) bot := by
  intro A B hAS hBS hdisj hcons
  classical
  have hgen : ∀ n : ℕ, ∀ (A B : Finset α), A ⊆ S → B ⊆ S → Disjoint A B →
      (S \ (A ∪ B)).card = n → ¬ Prov (A.toList ++ B.toList.map neg) bot →
      ∃ Δ : Finset α, Δ ⊆ S ∧ A ⊆ Δ ∧ Disjoint Δ B ∧
        ¬ Prov (Δ.toList ++ (S \ Δ).toList.map neg) bot := by
    intro n
    induction n with
    | zero =>
      intro A B hAS hBS hdisj hcard hcons
      refine ⟨A, hAS, Finset.Subset.refl A, hdisj, ?_⟩
      have hrem : S \ (A ∪ B) = ∅ := Finset.card_eq_zero.mp hcard
      have hSsub : S \ A ⊆ B := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxA⟩
        by_contra hxB
        have : x ∈ S \ (A ∪ B) :=
          Finset.mem_sdiff.mpr ⟨hxS, fun h => by
            rcases Finset.mem_union.mp h with hA | hB
            · exact hxA hA
            · exact hxB hB⟩
        rw [hrem] at this
        exact Finset.notMem_empty _ this
      intro hbot
      apply hcons
      refine hweak (fun θ hθ => ?_) hbot
      rcases List.mem_append.mp hθ with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
        exact List.mem_append_right _ (List.mem_map_of_mem
          (Finset.mem_toList.mpr (hSsub (Finset.mem_toList.mp hx))))
    | succ k ih =>
      intro A B hAS hBS hdisj hcard hcons
      have hne : (S \ (A ∪ B)).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨ψ, hψ⟩
      rcases Finset.mem_sdiff.mp hψ with ⟨hψS, hψnotAB⟩
      have hψA : ψ ∉ A := fun h => hψnotAB (Finset.mem_union_left _ h)
      have hψB : ψ ∉ B := fun h => hψnotAB (Finset.mem_union_right _ h)
      by_cases hA' : Prov ((insert ψ A).toList ++ B.toList.map neg) bot
      · have hB' : ¬ Prov (A.toList ++ (insert ψ B).toList.map neg) bot := by
          intro hB'
          apply hcons
          apply hsplit (ψ := ψ)
          · refine hweak (fun θ hθ => ?_) hA'
            rcases List.mem_append.mp hθ with h1 | h2
            · rcases Finset.mem_insert.mp (Finset.mem_toList.mp h1) with rfl | hmem
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ (Finset.mem_toList.mpr hmem))
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2)
          · refine hweak (fun θ hθ => ?_) hB'
            rcases List.mem_append.mp hθ with h1 | h2
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
            · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
              rcases Finset.mem_insert.mp (Finset.mem_toList.mp hx) with rfl | hmem
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hmem)))
        have hcard' : (S \ (A ∪ insert ψ B)).card = k := by
          have heq : S \ (A ∪ insert ψ B) = (S \ (A ∪ B)).erase ψ := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem hψ, hcard]
          omega
        rcases ih A (insert ψ B) hAS (Finset.insert_subset hψS hBS)
          (Finset.disjoint_insert_right.mpr ⟨hψA, hdisj⟩) hcard' hB' with
          ⟨Δ, hΔS, hAΔ, hΔB, hΔcons⟩
        exact ⟨Δ, hΔS, hAΔ, Finset.disjoint_of_subset_right (Finset.subset_insert ψ B) hΔB,
          hΔcons⟩
      · have hcard' : (S \ (insert ψ A ∪ B)).card = k := by
          have heq : S \ (insert ψ A ∪ B) = (S \ (A ∪ B)).erase ψ := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem hψ, hcard]
          omega
        rcases ih (insert ψ A) B (Finset.insert_subset hψS hAS) hBS
          (Finset.disjoint_insert_left.mpr ⟨hψB, hdisj⟩) hcard' hA' with
          ⟨Δ, hΔS, hAΔ, hΔB, hΔcons⟩
        exact ⟨Δ, hΔS, (Finset.subset_insert ψ A).trans hAΔ, hΔB, hΔcons⟩
  exact hgen (S \ (A ∪ B)).card A B hAS hBS hdisj rfl hcons

private theorem exists_signed_partition_avoiding {α : Type} [DecidableEq α]
    (neg : α → α) (Prov : List α → α → Prop) (bot : α)
    (hax : ∀ {Γ : List α} {χ : α}, χ ∈ Γ → Prov Γ χ)
    (hweak : ∀ {Γ Δ : List α} {χ : α}, (∀ θ ∈ Γ, θ ∈ Δ) → Prov Γ χ → Prov Δ χ)
    (hsplit : ∀ {Γ : List α} {ψ : α}, Prov (ψ :: Γ) bot → Prov (neg ψ :: Γ) bot → Prov Γ bot)
    (hdne : ∀ {Γ : List α} {ψ : α}, Prov (neg ψ :: Γ) bot → Prov Γ ψ)
    {S A : Finset α} {θ : α} (hAS : A ⊆ S) (hθS : θ ∈ S) (hAnot : ¬ Prov A.toList θ) :
    ∃ Δ : Finset α, Δ ⊆ S ∧ A ⊆ Δ ∧ θ ∉ Δ ∧
      ¬ Prov (Δ.toList ++ (S \ Δ).toList.map neg) bot := by
  have hθnotA : θ ∉ A := fun h => hAnot (hax (Finset.mem_toList.mpr h))
  have hcons : ¬ Prov (A.toList ++ ({θ} : Finset α).toList.map neg) bot := by
    intro hbot
    apply hAnot
    apply hdne
    refine hweak (fun η hη => ?_) hbot
    rcases List.mem_append.mp hη with h1 | h2
    · exact List.mem_cons_of_mem _ h1
    · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
      rw [Finset.mem_toList, Finset.mem_singleton] at hx
      subst hx
      exact List.mem_cons_self
  rcases exists_consistent_signed_partition neg Prov bot hweak hsplit S A {θ} hAS
      (Finset.singleton_subset_iff.mpr hθS)
      (Finset.disjoint_singleton_right.mpr hθnotA) hcons with
    ⟨Δ, hΔS, hAΔ, hdisj, hΔcons⟩
  exact ⟨Δ, hΔS, hAΔ, Finset.disjoint_singleton_right.mp hdisj, hΔcons⟩

private theorem card_filter_powerset_bounds {α : Type}
    (S : Finset α) (P : Finset α → Prop) [DecidablePred P]
    {Δ₀ : Finset α} (hΔ₀ : Δ₀ ∈ S.powerset.filter P) :
    1 ≤ (S.powerset.filter P).card ∧ (S.powerset.filter P).card ≤ 2 ^ S.card := by
  refine ⟨Finset.one_le_card.mpr ⟨Δ₀, hΔ₀⟩, ?_⟩
  calc (S.powerset.filter P).card ≤ S.powerset.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ S.card := Finset.card_powerset S

private theorem frege_boolean_soundness {B : Type u} [BooleanAlgebra B]
    {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (hprov : ∃ L, Frege.IsProof Γ L ∧ φ ∈ L) (v : ℕ → B)
    (hΓ : ∀ ψ ∈ Γ, Proposition.eval v ψ = ⊤) : Proposition.eval v φ = ⊤ := by
  rw [frege_provable_iff_hilbert] at hprov
  induction hprov with
  | ax hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ =>
    have hle : Proposition.eval v _ ≤ Proposition.eval v _ := himp_eq_top_iff.mp ih₁
    rw [ih₂] at hle
    exact top_unique hle
  | axK _ _ => exact heyting_axK_eq_top _ _
  | axS _ _ _ => exact heyting_axS_eq_top _ _ _
  | extra ha =>
    rcases ha with hi | ⟨a, rfl⟩
    · exact heyting_ipc_ax_eq_top v hi
    · change ((Proposition.eval v a ⇨ ⊥) ⇨ ⊥) ⇨ Proposition.eval v a = ⊤
      rw [himp_bot, himp_bot, compl_compl, himp_self]

/-- Two-valued (`Bool`) soundness and completeness of classical `Frege.IsProof` derivability
(`iff`). -/
theorem frege_bool_completeness_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔
      ∀ v : ℕ → Bool,
        (∀ ψ ∈ Γ, Proposition.eval v ψ = true) → Proposition.eval v φ = true := by
  constructor
  · rintro ⟨L, hL, hφ⟩ v hΓ
    exact hL.eval hΓ φ hφ
  · intro hsem
    by_contra hnot
    classical
    let S : Finset (Proposition ℕ) := (φ :: Γ).foldr (fun θ acc => ipcSubforms θ ∪ acc) ∅
    have hmem_fold : ∀ {L : List (Proposition ℕ)} {θ : Proposition ℕ}, θ ∈ L →
        ipcSubforms θ ⊆ L.foldr (fun η acc => ipcSubforms η ∪ acc) ∅ := by
      intro L θ hθ
      induction L with
      | nil => cases hθ
      | cons _ _ ih =>
        rcases List.mem_cons.mp hθ with rfl | htl
        · exact Finset.subset_union_left
        · exact (ih htl).trans Finset.subset_union_right
    have hS_closed : ∀ ψ ∈ S, ipcSubforms ψ ⊆ S := by
      intro ψ hψ
      have haux : ∀ (L : List (Proposition ℕ)),
          ψ ∈ L.foldr (fun η acc => ipcSubforms η ∪ acc) ∅ →
          ipcSubforms ψ ⊆ L.foldr (fun η acc => ipcSubforms η ∪ acc) ∅ := by
        intro L hL
        induction L with
        | nil => exact (Finset.notMem_empty _ hL).elim
        | cons _ _ ih =>
          rcases Finset.mem_union.mp hL with ha | htl
          · exact (ipcSubforms_subset_of_mem ha).trans Finset.subset_union_left
          · exact (ih htl).trans Finset.subset_union_right
      exact haux (φ :: Γ) hψ
    have hφS : φ ∈ S := hmem_fold List.mem_cons_self (mem_ipcSubforms_self φ)
    have hΓS : Γ.toFinset ⊆ S := fun ψ hψ =>
      hmem_fold (List.mem_cons_of_mem φ (List.mem_toFinset.mp hψ)) (mem_ipcSubforms_self ψ)
    have hΓnot : ¬ (∃ L, Frege.IsProof Γ.toFinset.toList L ∧ φ ∈ L) := fun hp =>
      hnot (frege_weaken (fun θ hθ => List.mem_toFinset.mp (Finset.mem_toList.mp hθ)) hp)
    rcases exists_signed_partition_avoiding Proposition.neg
        (fun Δ ψ => ∃ L, Frege.IsProof Δ L ∧ ψ ∈ L) .falsum
        (fun hm => ⟨_, Frege.IsProof.nil.hyp hm, List.mem_cons_self⟩)
        (fun hsub h => frege_weaken hsub h)
        (fun h1 h2 => frege_mp (frege_deduct_mp h2) (frege_deduct_mp h1))
        (fun h => frege_mp ⟨_, Frege.IsProof.nil.ax (.dne _), List.mem_cons_self⟩
          (frege_deduct_mp h))
        hΓS hφS hΓnot with
      ⟨Δ, _, hΓΔ, hφnotΔ, hΔcons⟩
    let ctx := Δ.toList ++ (S \ Δ).toList.map Proposition.neg
    have hmem_ctx : ∀ {ψ : Proposition ℕ}, ψ ∈ Δ →
        ∃ L, Frege.IsProof ctx L ∧ ψ ∈ L := fun hψ =>
      ⟨_, Frege.IsProof.nil.hyp (List.mem_append_left _ (Finset.mem_toList.mpr hψ)),
        List.mem_cons_self⟩
    have hneg_ctx : ∀ {ψ : Proposition ℕ}, ψ ∈ S → ψ ∉ Δ →
        ∃ L, Frege.IsProof ctx L ∧ ψ.neg ∈ L := fun hψS hψΔ =>
      ⟨_, Frege.IsProof.nil.hyp (List.mem_append_right _ (List.mem_map_of_mem
        (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hψS, hψΔ⟩)))), List.mem_cons_self⟩
    have hclosed : ∀ {ψ : Proposition ℕ}, ψ ∈ S →
        (∃ L, Frege.IsProof ctx L ∧ ψ ∈ L) → ψ ∈ Δ := by
      intro ψ hψS hp
      by_contra hψΔ
      exact hΔcons (frege_mp (hneg_ctx hψS hψΔ) hp)
    let v : ℕ → Bool := fun p => decide (.atom p ∈ Δ)
    have htruth : ∀ {ψ : Proposition ℕ}, ψ ∈ S → (Proposition.eval v ψ = true ↔ ψ ∈ Δ) := by
      intro ψ
      induction ψ with
      | atom _ =>
        intro _
        simp only [Proposition.eval_atom_bool, v, decide_eq_true_eq]
      | falsum =>
        intro _
        constructor
        · intro h; cases h
        · intro h; exact (hΔcons (hmem_ctx h)).elim
      | and a b iha ihb =>
        intro hab
        rcases (ipcForm_children_mem hS_closed).left hab with ⟨haS, hbS⟩
        rw [Proposition.eval_and_bool, Bool.and_eq_true, iha haS, ihb hbS]
        constructor
        · rintro ⟨ha, hb⟩
          exact hclosed hab (frege_mp (frege_mp
            ⟨_, Frege.IsProof.nil.ax (.andIntro a b), List.mem_cons_self⟩
            (hmem_ctx ha)) (hmem_ctx hb))
        · intro h
          exact ⟨hclosed haS (frege_mp
              ⟨_, Frege.IsProof.nil.ax (.andElimL a b), List.mem_cons_self⟩ (hmem_ctx h)),
            hclosed hbS (frege_mp
              ⟨_, Frege.IsProof.nil.ax (.andElimR a b), List.mem_cons_self⟩ (hmem_ctx h))⟩
      | or a b iha ihb =>
        intro hab
        rcases (ipcForm_children_mem hS_closed).right.left hab with ⟨haS, hbS⟩
        rw [Proposition.eval_or_bool, Bool.or_eq_true, iha haS, ihb hbS]
        constructor
        · rintro (ha | hb)
          · exact hclosed hab (frege_mp
              ⟨_, Frege.IsProof.nil.ax (.orIntroL a b), List.mem_cons_self⟩ (hmem_ctx ha))
          · exact hclosed hab (frege_mp
              ⟨_, Frege.IsProof.nil.ax (.orIntroR a b), List.mem_cons_self⟩ (hmem_ctx hb))
        · intro h
          by_contra hnor
          push Not at hnor
          exact hΔcons (frege_mp (frege_mp (frege_mp
            ⟨_, Frege.IsProof.nil.ax (.orElim a b .falsum), List.mem_cons_self⟩
            (hneg_ctx haS hnor.left)) (hneg_ctx hbS hnor.right)) (hmem_ctx h))
      | imp a b iha ihb =>
        intro hab
        rcases (ipcForm_children_mem hS_closed).right.right hab with ⟨haS, hbS⟩
        rw [Proposition.eval_imp_bool, Bool.or_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, iha haS, ihb hbS]
        constructor
        · intro himp
          by_cases ha : a ∈ Δ
          · exact hclosed hab (frege_mp
              ⟨_, Frege.IsProof.nil.ax (.k b a), List.mem_cons_self⟩
              (hmem_ctx (himp.resolve_left (not_not.mpr ha))))
          · apply hclosed hab
            apply frege_deduct_mp
            exact frege_mp (frege_exFalso _ b)
              (frege_mp (frege_weaken (fun _ hm => List.mem_cons_of_mem a hm)
                (hneg_ctx haS ha)) ⟨_, Frege.IsProof.nil.hyp List.mem_cons_self,
                  List.mem_cons_self⟩)
        · intro h
          by_cases ha : a ∈ Δ
          · exact Or.inr (hclosed hbS (frege_mp (hmem_ctx h) (hmem_ctx ha)))
          · exact Or.inl ha
    have hΓtrue : ∀ ψ ∈ Γ, Proposition.eval v ψ = true := fun ψ hψ =>
      (htruth (hΓS (List.mem_toFinset.mpr hψ))).mpr (hΓΔ (List.mem_toFinset.mpr hψ))
    have hφtrue : Proposition.eval v φ = true := hsem v hΓtrue
    have hφΔ : φ ∈ Δ := (htruth hφS).mp hφtrue
    exact hφnotΔ hφΔ

/-- Boolean-algebra soundness and completeness of classical `Frege.IsProof` derivability
(`iff`). -/
theorem frege_boolean_completeness_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔
      ∀ (B : Type) [BooleanAlgebra B] (v : ℕ → B),
        (∀ ψ ∈ Γ, Proposition.eval v ψ = ⊤) → Proposition.eval v φ = ⊤ := by
  constructor
  · intro h B _ v hΓ
    exact frege_boolean_soundness h v hΓ
  · intro h
    exact (frege_bool_completeness_iff Γ φ).mpr fun v hΓ => h Bool v hΓ

/-! #### Core IPC negation lemmas for Glivenko (1929) & Gödel–Gentzen (1933) -/

private theorem ipc_dneg_intro {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (h : IPCProvable Γ φ) : IPCProvable Γ (ipcDneg φ) := by
  apply ipc_deduct_mp
  exact .mp (.ax List.mem_cons_self) (ipc_weaken (fun _ hm => List.mem_cons_of_mem _ hm) h)

private theorem ipc_tneg_elim {Γ : List (Proposition ℕ)} (φ : Proposition ℕ) :
    IPCProvable Γ (.imp (ipcDneg φ.neg) φ.neg) := by
  apply ipc_deduct_mp
  apply ipc_deduct_mp
  have hφ : IPCProvable (φ :: ipcDneg φ.neg :: Γ) φ := .ax List.mem_cons_self
  have htneg : IPCProvable (φ :: ipcDneg φ.neg :: Γ) (ipcDneg φ.neg) :=
    .ax (List.mem_cons_of_mem _ List.mem_cons_self)
  exact .mp htneg (ipc_dneg_intro hφ)

private theorem ipc_dneg_mp {Γ : List (Proposition ℕ)} {φ ψ : Proposition ℕ}
    (hf : IPCProvable Γ (ipcDneg (.imp φ ψ))) (hx : IPCProvable Γ (ipcDneg φ)) :
    IPCProvable Γ (ipcDneg ψ) := by
  apply ipc_deduct_mp
  have hw : ∀ {θ}, IPCProvable Γ θ → IPCProvable (ψ.neg :: Γ) θ :=
    ipc_weaken (fun _ hm => List.mem_cons_of_mem _ hm)
  have hnimp : IPCProvable (ψ.neg :: Γ) (Proposition.imp φ ψ).neg := by
    apply ipc_deduct_mp
    have hnφ : IPCProvable (Proposition.imp φ ψ :: ψ.neg :: Γ) φ.neg := by
      apply ipc_deduct_mp
      have hφ : IPCProvable (φ :: Proposition.imp φ ψ :: ψ.neg :: Γ) φ := .ax List.mem_cons_self
      have himp : IPCProvable (φ :: Proposition.imp φ ψ :: ψ.neg :: Γ) (.imp φ ψ) :=
        .ax (List.mem_cons_of_mem _ List.mem_cons_self)
      have hnψ : IPCProvable (φ :: Proposition.imp φ ψ :: ψ.neg :: Γ) ψ.neg :=
        .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact .mp hnψ (.mp himp hφ)
    exact .mp (ipc_weaken (fun _ hm => List.mem_cons_of_mem _ hm) (hw hx)) hnφ
  exact .mp (hw hf) hnimp

private theorem ipc_dneg_dne (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    IPCProvable Γ (ipcDneg (.imp (ipcDneg φ) φ)) := by
  apply ipc_deduct_mp
  have hmain : IPCProvable ((Proposition.imp (ipcDneg φ) φ).neg :: Γ)
      (Proposition.imp (ipcDneg φ) φ).neg := .ax List.mem_cons_self
  have hnφ : IPCProvable ((Proposition.imp (ipcDneg φ) φ).neg :: Γ) φ.neg := by
    apply ipc_deduct_mp
    have hφ : IPCProvable (φ :: (Proposition.imp (ipcDneg φ) φ).neg :: Γ) φ :=
      .ax List.mem_cons_self
    have hm : IPCProvable (φ :: (Proposition.imp (ipcDneg φ) φ).neg :: Γ)
        (Proposition.imp (ipcDneg φ) φ).neg :=
      .ax (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .mp hm (.mp (.axK φ (ipcDneg φ)) hφ)
  have hdne : IPCProvable ((Proposition.imp (ipcDneg φ) φ).neg :: Γ) (.imp (ipcDneg φ) φ) := by
    apply ipc_deduct_mp
    have hnnφ : IPCProvable (ipcDneg φ :: (Proposition.imp (ipcDneg φ) φ).neg :: Γ) (ipcDneg φ) :=
      .ax List.mem_cons_self
    have hnφ' : IPCProvable (ipcDneg φ :: (Proposition.imp (ipcDneg φ) φ).neg :: Γ) φ.neg :=
      ipc_weaken (fun _ hm => List.mem_cons_of_mem (ipcDneg φ) hm) hnφ
    exact .mp (.exFalso φ) (.mp hnnφ hnφ')
  exact .mp hmain hdne

private theorem ipc_dneg_bot (Γ : List (Proposition ℕ)) :
    IPCProvable Γ (.imp (ipcDneg .falsum) .falsum) := by
  apply ipc_deduct_mp
  exact .mp (.ax List.mem_cons_self) (ipc_imp_self _ .falsum)

/-- V. Glivenko's double-negation theorem (1929, `iff`, exact locator not verified offline):
`Γ ⊢_CPC φ` iff `Γ ⊢_IPC ¬¬φ`. -/
theorem glivenko_double_negation_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔ IPCProvable Γ (ipcDneg φ) := by
  constructor
  · intro h
    rw [frege_provable_iff_hilbert] at h
    induction h with
    | ax hm => exact ipc_dneg_intro (.ax hm)
    | mp _ _ ih₁ ih₂ => exact ipc_dneg_mp ih₁ ih₂
    | axK a b => exact ipc_dneg_intro (.axK a b)
    | axS a b c => exact ipc_dneg_intro (.axS a b c)
    | extra ha =>
      rcases ha with hi | ⟨a, rfl⟩
      · exact ipc_dneg_intro (isIPCAx_to_ipc hi)
      · exact ipc_dneg_dne Γ a
  · intro h
    exact frege_mp ⟨_, Frege.IsProof.nil.ax (.dne φ), List.mem_cons_self⟩ (ipc_to_frege_direct h)

/-- Glivenko's theorem for negated formulas: `Γ ⊢_CPC ¬φ` iff `Γ ⊢_IPC ¬φ`. -/
theorem glivenko_neg_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ.neg ∈ L) ↔ IPCProvable Γ φ.neg := by
  constructor
  · intro h
    exact .mp (ipc_tneg_elim φ) ((glivenko_double_negation_iff Γ φ.neg).mp h)
  · exact ipc_to_frege_direct

/-- Glivenko's equiconsistency theorem: `Γ ⊢_CPC ⊥` iff `Γ ⊢_IPC ⊥`. -/
theorem glivenko_falsum_iff (Γ : List (Proposition ℕ)) :
    (∃ L, Frege.IsProof Γ L ∧ .falsum ∈ L) ↔ IPCProvable Γ .falsum := by
  constructor
  · intro h
    exact .mp (ipc_dneg_bot Γ) ((glivenko_double_negation_iff Γ .falsum).mp h)
  · exact ipc_to_frege_direct

/-- K. Gödel and G. Gentzen's (1933, exact locators not verified offline) negative translation
`Proposition ℕ → Proposition ℕ`. -/
@[expose] def godelGentzenTrans : Proposition ℕ → Proposition ℕ
  | .atom p => ipcDneg (.atom p)
  | .falsum => .falsum
  | .and φ ψ => .and (godelGentzenTrans φ) (godelGentzenTrans ψ)
  | .or φ ψ => (Proposition.and (godelGentzenTrans φ).neg (godelGentzenTrans ψ).neg).neg
  | .imp φ ψ => .imp (godelGentzenTrans φ) (godelGentzenTrans ψ)

/-- Double-negation stability in `IPC` of `godelGentzenTrans φ`. -/
theorem godelGentzenTrans_dneg_stable (φ : Proposition ℕ) :
    IPCProvable [] (.imp (ipcDneg (godelGentzenTrans φ)) (godelGentzenTrans φ)) := by
  induction φ with
  | atom p => exact ipc_tneg_elim (Proposition.atom p).neg
  | falsum => exact ipc_dneg_bot []
  | and a b iha ihb =>
    apply ipc_deduct_mp
    have hnn : IPCProvable [ipcDneg (godelGentzenTrans (.and a b))]
        (ipcDneg (.and (godelGentzenTrans a) (godelGentzenTrans b))) :=
      .ax List.mem_cons_self
    have hna : IPCProvable [ipcDneg (godelGentzenTrans (.and a b))]
        (ipcDneg (godelGentzenTrans a)) :=
      ipc_dneg_mp (ipc_dneg_intro (.andElimL _ _)) hnn
    have hnb : IPCProvable [ipcDneg (godelGentzenTrans (.and a b))]
        (ipcDneg (godelGentzenTrans b)) :=
      ipc_dneg_mp (ipc_dneg_intro (.andElimR _ _)) hnn
    have ha := IPCProvable.mp (ipc_weaken (fun _ hm => (List.not_mem_nil hm).elim) iha) hna
    have hb := IPCProvable.mp (ipc_weaken (fun _ hm => (List.not_mem_nil hm).elim) ihb) hnb
    exact .mp (.mp (.andIntro _ _) ha) hb
  | or a b _ _ =>
    exact ipc_tneg_elim (.and (godelGentzenTrans a).neg (godelGentzenTrans b).neg)
  | imp a b _ ihb =>
    apply ipc_deduct_mp
    apply ipc_deduct_mp
    have hnn : IPCProvable [godelGentzenTrans a, ipcDneg (godelGentzenTrans (.imp a b))]
        (ipcDneg (.imp (godelGentzenTrans a) (godelGentzenTrans b))) :=
      .ax (List.mem_cons_of_mem _ List.mem_cons_self)
    have ha : IPCProvable [godelGentzenTrans a, ipcDneg (godelGentzenTrans (.imp a b))]
        (godelGentzenTrans a) := .ax List.mem_cons_self
    have hnnb := ipc_dneg_mp hnn (ipc_dneg_intro ha)
    exact .mp (ipc_weaken (fun _ hm => (List.not_mem_nil hm).elim) ihb) hnnb

/-- Classical equivalence of `φ` and `godelGentzenTrans φ` in `Frege.IsProof`. -/
theorem godelGentzenTrans_frege_equiv (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof [] L ∧ Proposition.imp φ (godelGentzenTrans φ) ∈ L) ∧
      (∃ L, Frege.IsProof [] L ∧ Proposition.imp (godelGentzenTrans φ) φ ∈ L) := by
  have hcpc_eval : ∀ (v : ℕ → Bool) (ψ : Proposition ℕ),
      Proposition.eval v (godelGentzenTrans ψ) = Proposition.eval v ψ := by
    intro v ψ
    induction ψ with
    | atom p =>
      simp only [godelGentzenTrans, ipcDneg, Proposition.neg, Proposition.eval_imp_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases v p <;> decide
    | falsum => rfl
    | and a b iha ihb =>
      simp only [godelGentzenTrans, Proposition.eval_and_bool, iha, ihb]
    | or a b iha ihb =>
      simp only [godelGentzenTrans, Proposition.neg, Proposition.eval_imp_bool,
        Proposition.eval_and_bool, Proposition.eval_or_bool, Proposition.eval_bot_bool, iha, ihb]
      cases Proposition.eval v a <;> cases Proposition.eval v b <;> decide
    | imp a b iha ihb =>
      simp only [godelGentzenTrans, Proposition.eval_imp_bool, iha, ihb]
  refine ⟨?_, ?_⟩
  · refine (frege_bool_completeness_iff [] (.imp φ (godelGentzenTrans φ))).mpr (fun v _ => ?_)
    simp only [Proposition.eval_imp_bool, hcpc_eval v φ]
    cases Proposition.eval v φ <;> decide
  · refine (frege_bool_completeness_iff [] (.imp (godelGentzenTrans φ) φ)).mpr (fun v _ => ?_)
    simp only [Proposition.eval_imp_bool, hcpc_eval v φ]
    cases Proposition.eval v φ <;> decide

private theorem ipc_neg_and_of_proj {Γ : List (Proposition ℕ)} {a b : Proposition ℕ}
    (hproj : IPCProvable (Proposition.and a.neg b.neg :: a :: Γ) a.neg) :
    IPCProvable Γ (.imp a (Proposition.and a.neg b.neg).neg) :=
  ipc_deduct_mp (ipc_deduct_mp (.mp hproj (.ax (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- K. Gödel and G. Gentzen's negative translation theorem (1933, `iff`, exact locators not
verified offline): `Γ ⊢_CPC φ` iff `Γ^g ⊢_IPC φ^g`. -/
theorem godel_gentzen_negative_translation_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔
      IPCProvable (Γ.map godelGentzenTrans) (godelGentzenTrans φ) := by
  constructor
  · intro h
    rw [frege_provable_iff_hilbert] at h
    induction h with
    | ax hm => exact .ax (List.mem_map_of_mem hm)
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axK a b => exact .axK (godelGentzenTrans a) (godelGentzenTrans b)
    | axS a b c => exact .axS (godelGentzenTrans a) (godelGentzenTrans b) (godelGentzenTrans c)
    | extra ha =>
      rcases ha with hi | ⟨a, rfl⟩
      · cases hi with
        | andElimL a b => exact .andElimL (godelGentzenTrans a) (godelGentzenTrans b)
        | andElimR a b => exact .andElimR (godelGentzenTrans a) (godelGentzenTrans b)
        | andIntro a b => exact .andIntro (godelGentzenTrans a) (godelGentzenTrans b)
        | orIntroL a b =>
          exact ipc_neg_and_of_proj (.mp (.andElimL _ _) (.ax List.mem_cons_self))
        | orIntroR a b =>
          exact ipc_deduct_mp (ipc_deduct_mp
            (.mp (.mp (.andElimR _ _) (.ax List.mem_cons_self))
              (.ax (List.mem_cons_of_mem _ List.mem_cons_self))))
        | orElim a b c =>
          apply ipc_deduct_mp
          apply ipc_deduct_mp
          apply ipc_deduct_mp
          apply IPCProvable.mp (ipc_weaken (fun _ hm => (List.not_mem_nil hm).elim)
            (godelGentzenTrans_dneg_stable c))
          apply ipc_deduct_mp
          let Δ := (godelGentzenTrans c).neg :: godelGentzenTrans (.or a b) ::
            Proposition.imp (godelGentzenTrans b) (godelGentzenTrans c) ::
            Proposition.imp (godelGentzenTrans a) (godelGentzenTrans c) :: Γ.map godelGentzenTrans
          have hnc : IPCProvable Δ (godelGentzenTrans c).neg := .ax List.mem_cons_self
          have hor : IPCProvable Δ (godelGentzenTrans (.or a b)) :=
            .ax (List.mem_cons_of_mem _ List.mem_cons_self)
          have hbc : IPCProvable Δ (.imp (godelGentzenTrans b) (godelGentzenTrans c)) :=
            .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hac : IPCProvable Δ (.imp (godelGentzenTrans a) (godelGentzenTrans c)) :=
            .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
          exact .mp hor (.mp (.mp (.andIntro _ _) (ipc_imp_trans hac hnc)) (ipc_imp_trans hbc hnc))
        | exFalso a => exact .exFalso (godelGentzenTrans a)
      · exact ipc_weaken (fun _ hm => (List.not_mem_nil hm).elim)
          (godelGentzenTrans_dneg_stable a)
  · intro h
    have hcpc := ipc_to_frege_direct h
    have hfrom : ∃ L, Frege.IsProof Γ L ∧ godelGentzenTrans φ ∈ L := by
      refine frege_cut (fun θ hθ => ?_) hcpc
      rcases List.mem_map.mp hθ with ⟨ψ, hψ, rfl⟩
      exact frege_mp (frege_weaken (fun _ hm => (List.not_mem_nil hm).elim)
        (godelGentzenTrans_frege_equiv ψ).left)
        ⟨_, Frege.IsProof.nil.hyp hψ, List.mem_cons_self⟩
    exact frege_mp (frege_weaken (fun _ hm => (List.not_mem_nil hm).elim)
      (godelGentzenTrans_frege_equiv φ).right) hfrom

/-! ### 2. Kripke bounded finite-model property, computable decidability, & disjunction property -/

/-- Computable finite partially-ordered Kripke model for intuitionistic propositional logic on
`Fin m`. -/
structure FinPosetKripke (m : ℕ) where
  /-- Reflexive, transitive, antisymmetric accessibility relation on `Fin m`. -/
  leRel : Fin m → Fin m → Bool
  /-- Monotone Boolean valuation of atomic propositions. -/
  val : Fin m → ℕ → Bool
  /-- Reflexivity of `leRel`. -/
  refl : ∀ w : Fin m, leRel w w = true
  /-- Transitivity of `leRel`. -/
  trans : ∀ u v w : Fin m, leRel u v = true → leRel v w = true → leRel u w = true
  /-- Antisymmetry of `leRel`. -/
  antisymm : ∀ u v : Fin m, leRel u v = true → leRel v u = true → u = v
  /-- Heredity (monotonicity) of `val` along `leRel`. -/
  monotone_val : ∀ (u v : Fin m) (p : ℕ), leRel u v = true → val u p = true → val v p = true

/-- Computable intuitionistic Kripke forcing relation `M, w ⊨_IPC φ`. -/
@[expose] def ipcKripkeForces {m : ℕ} (M : FinPosetKripke m) (w : Fin m) : Proposition ℕ → Bool
  | .atom p => M.val w p
  | .falsum => false
  | .and φ ψ => ipcKripkeForces M w φ && ipcKripkeForces M w ψ
  | .or φ ψ => ipcKripkeForces M w φ || ipcKripkeForces M w ψ
  | .imp φ ψ =>
      decide (∀ v : Fin m, M.leRel w v = true →
        ipcKripkeForces M v φ = true → ipcKripkeForces M v ψ = true)

/-! #### Computable upset Heyting algebra of any finite preorder (shared by IPC and S4) -/

private structure PreorderUpset {m : ℕ} (acc : Fin m → Fin m → Bool) where
  carrier : Finset (Fin m)
  upward : ∀ u ∈ carrier, ∀ v : Fin m, acc u v = true → v ∈ carrier

private theorem preorderUpset_ext {m : ℕ} {acc : Fin m → Fin m → Bool}
    {U V : PreorderUpset acc} (h : U.carrier = V.carrier) : U = V := by
  cases U
  cases V
  simp only [PreorderUpset.mk.injEq]
  exact h

@[instance_reducible]
private def preorderUpsetHeyting {m : ℕ} (acc : Fin m → Fin m → Bool)
    (hrefl : ∀ w : Fin m, acc w w = true)
    (htrans : ∀ u v w : Fin m, acc u v = true → acc v w = true → acc u w = true) :
    HeytingAlgebra (PreorderUpset acc) where
  le U V := U.carrier ⊆ V.carrier
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := preorderUpset_ext (Finset.Subset.antisymm h₁ h₂)
  sup U V :=
    ⟨U.carrier ∪ V.carrier, fun u hu v huv => by
      rcases Finset.mem_union.mp hu with hU | hV
      · exact Finset.mem_union_left _ (U.upward u hU v huv)
      · exact Finset.mem_union_right _ (V.upward u hV v huv)⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset
  inf U V :=
    ⟨U.carrier ∩ V.carrier, fun u hu v huv =>
      Finset.mem_inter.mpr ⟨U.upward u (Finset.mem_inter.mp hu).left v huv,
        V.upward u (Finset.mem_inter.mp hu).right v huv⟩⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ := Finset.subset_inter
  top := ⟨Finset.univ, fun _ _ _ _ => Finset.mem_univ _⟩
  le_top _ _ _ := Finset.mem_univ _
  bot := ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim⟩
  bot_le _ _ h := (Finset.notMem_empty _ h).elim
  himp U V :=
    ⟨Finset.univ.filter (fun u => ∀ v : Fin m, acc u v = true → v ∈ U.carrier → v ∈ V.carrier),
      fun u hu w huw => by
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, fun v hwv hvU => hu.right v (htrans u w v huw hwv) hvU⟩⟩
  le_himp_iff U V W := by
    constructor
    · intro h u hu
      rcases Finset.mem_inter.mp hu with ⟨hU, hV⟩
      exact (Finset.mem_filter.mp (h hU)).right u (hrefl u) hV
    · intro h u hu
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _,
        fun v huv hvV => h (Finset.mem_inter.mpr ⟨U.upward u hu v huv, hvV⟩)⟩
  compl U :=
    ⟨Finset.univ.filter (fun u =>
        ∀ v : Fin m, acc u v = true → v ∈ U.carrier → v ∈ (∅ : Finset (Fin m))),
      fun u hu w huw => by
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, fun v hwv hvU => hu.right v (htrans u w v huw hwv) hvU⟩⟩
  himp_bot _ := rfl

/-- Heredity (monotonicity) of `ipcKripkeForces` along the poset order of `FinPosetKripke m`. -/
theorem ipcKripkeForces_monotone {m : ℕ} (M : FinPosetKripke m) {u v : Fin m}
    (φ : Proposition ℕ) (huv : M.leRel u v = true) (hu : ipcKripkeForces M u φ = true) :
    ipcKripkeForces M v φ = true := by
  induction φ generalizing u v with
  | atom p => exact M.monotone_val u v p huv hu
  | falsum => cases hu
  | and _ _ iha ihb =>
    simp only [ipcKripkeForces, Bool.and_eq_true] at hu ⊢
    exact ⟨iha huv hu.left, ihb huv hu.right⟩
  | or _ _ iha ihb =>
    simp only [ipcKripkeForces, Bool.or_eq_true] at hu ⊢
    exact hu.elim (fun ha => Or.inl (iha huv ha)) (fun hb => Or.inr (ihb huv hb))
  | imp _ _ _ _ =>
    rw [ipcKripkeForces, decide_eq_true_eq] at hu ⊢
    intro w hvw hwa
    exact hu w (M.trans u v w huv hvw) hwa

/-- Soundness of `IPCProvable` under `ipcKripkeForces` on every `FinPosetKripke m`. -/
theorem ipcKripkeForces_sound {m : ℕ} (M : FinPosetKripke m) (u : Fin m)
    {Γ : List (Proposition ℕ)} {φ : Proposition ℕ} (hprov : IPCProvable Γ φ)
    (hΓ : ∀ ψ ∈ Γ, ipcKripkeForces M u ψ = true) :
    ipcKripkeForces M u φ = true := by
  let _ : HeytingAlgebra (PreorderUpset M.leRel) := preorderUpsetHeyting M.leRel M.refl M.trans
  let up : ℕ → PreorderUpset M.leRel := fun p =>
    ⟨Finset.univ.filter (fun w => M.val w p = true), fun a ha b hab =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        M.monotone_val a b p hab (Finset.mem_filter.mp ha).right⟩⟩
  have heval : ∀ (ψ : Proposition ℕ) (w : Fin m),
      w ∈ (Proposition.eval up ψ).carrier ↔ ipcKripkeForces M w ψ = true := by
    intro ψ
    induction ψ with
    | atom _ =>
      intro w
      simp only [Proposition.eval, up, ipcKripkeForces, Finset.mem_filter, Finset.mem_univ,
        true_and]
    | falsum =>
      intro w
      change w ∈ (∅ : Finset (Fin m)) ↔ false = true
      simp only [Finset.notMem_empty, Bool.false_eq_true]
    | and a b iha ihb =>
      intro w
      change w ∈ (Proposition.eval up a).carrier ∩ (Proposition.eval up b).carrier ↔
        (ipcKripkeForces M w a && ipcKripkeForces M w b) = true
      rw [Finset.mem_inter, Bool.and_eq_true, iha, ihb]
    | or a b iha ihb =>
      intro w
      change w ∈ (Proposition.eval up a).carrier ∪ (Proposition.eval up b).carrier ↔
        (ipcKripkeForces M w a || ipcKripkeForces M w b) = true
      rw [Finset.mem_union, Bool.or_eq_true, iha, ihb]
    | imp a b iha ihb =>
      intro w
      rw [ipcKripkeForces, decide_eq_true_eq]
      change w ∈ Finset.univ.filter (fun x => ∀ y : Fin m, M.leRel x y = true →
          y ∈ (Proposition.eval up a).carrier → y ∈ (Proposition.eval up b).carrier) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iha, ihb]
  have hconj : ∀ (Δ : List (Proposition ℕ)) (χ : Proposition ℕ),
      IPCProvable Δ χ → (∀ ψ ∈ Δ, ipcKripkeForces M u ψ = true) →
      ipcKripkeForces M u χ = true := by
    intro Δ
    induction Δ with
    | nil =>
      intro χ hχ _
      have htop : Proposition.eval up χ = ⊤ :=
        ipc_heyting_soundness hχ up (fun _ hm => (List.not_mem_nil hm).elim)
      have huMem : u ∈ (Proposition.eval up χ).carrier := by
        rw [htop]
        exact Finset.mem_univ u
      exact (heval χ u).mp huMem
    | cons a _ ih =>
      intro χ hχ hΔ
      have himp := ih (.imp a χ) (ipc_deduct_mp hχ)
        (fun ψ hψ => hΔ ψ (List.mem_cons_of_mem a hψ))
      rw [ipcKripkeForces, decide_eq_true_eq] at himp
      exact himp u (M.refl u) (hΔ a List.mem_cons_self)
  exact hconj Γ φ hprov hΓ

private def IsSPrime (S Δ : Finset (Proposition ℕ)) : Prop :=
  Δ ⊆ S ∧
    ¬ IPCProvable Δ.toList .falsum ∧
    (∀ ψ ∈ S, IPCProvable Δ.toList ψ → ψ ∈ Δ) ∧
    (∀ α β : Proposition ℕ, .or α β ∈ Δ → α ∈ Δ ∨ β ∈ Δ)

private theorem exists_sPrime_avoiding {S Δ₀ : Finset (Proposition ℕ)} {χ : Proposition ℕ}
    (hSclosed : ∀ ψ ∈ S, ipcSubforms ψ ⊆ S) (hΔ₀S : Δ₀ ⊆ S)
    (hnot : ¬ IPCProvable Δ₀.toList χ) :
    ∃ Δ : Finset (Proposition ℕ), IsSPrime S Δ ∧ Δ₀ ⊆ Δ ∧ ¬ IPCProvable Δ.toList χ := by
  classical
  have hmax : ∀ n : ℕ, ∀ (Δ : Finset (Proposition ℕ)), Δ ⊆ S → (S \ Δ).card = n →
      ¬ IPCProvable Δ.toList χ →
      ∃ Δ' : Finset (Proposition ℕ), Δ' ⊆ S ∧ Δ ⊆ Δ' ∧ ¬ IPCProvable Δ'.toList χ ∧
        ∀ θ ∈ S, θ ∉ Δ' → IPCProvable (θ :: Δ'.toList) χ := by
    intro n
    induction n with
    | zero =>
      intro Δ hΔS hcard hΔnot
      have hSsub : S ⊆ Δ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
      exact ⟨Δ, hΔS, Finset.Subset.refl _, hΔnot, fun θ hθS hθΔ => (hθΔ (hSsub hθS)).elim⟩
    | succ k ih =>
      intro Δ hΔS hcard hΔnot
      by_cases hex : ∃ θ ∈ S \ Δ, ¬ IPCProvable (θ :: Δ.toList) χ
      · rcases hex with ⟨θ, hθ, hθnot⟩
        have hθS : θ ∈ S := (Finset.mem_sdiff.mp hθ).left
        have hcons' : ¬ IPCProvable (insert θ Δ).toList χ := by
          intro hp
          apply hθnot
          refine ipc_weaken (fun η hη => ?_) hp
          rcases Finset.mem_insert.mp (Finset.mem_toList.mp hη) with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem θ (Finset.mem_toList.mpr hmem)
        have hcard' : (S \ insert θ Δ).card = k := by
          have heq : S \ insert θ Δ = (S \ Δ).erase θ := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem hθ, hcard]
          omega
        rcases ih (insert θ Δ) (Finset.insert_subset hθS hΔS) hcard' hcons' with
          ⟨Δ', hΔ'S, hsub', hnot', hmax'⟩
        exact ⟨Δ', hΔ'S, (Finset.subset_insert θ Δ).trans hsub', hnot', hmax'⟩
      · push Not at hex
        exact ⟨Δ, hΔS, Finset.Subset.refl _, hΔnot,
          fun θ hθS hθΔ => hex θ (Finset.mem_sdiff.mpr ⟨hθS, hθΔ⟩)⟩
  rcases hmax (S \ Δ₀).card Δ₀ hΔ₀S rfl hnot with ⟨Δ, hΔS, hΔ₀Δ, hΔnot, hΔmax⟩
  refine ⟨Δ, ⟨hΔS, ?_, ?_, ?_⟩, hΔ₀Δ, hΔnot⟩
  · intro hbot
    exact hΔnot (.mp (.exFalso χ) hbot)
  · intro ψ hψS hprov
    by_contra hψΔ
    exact hΔnot (.mp (ipc_deduct_mp (hΔmax ψ hψS hψΔ)) hprov)
  · intro α β hor
    rcases (ipcForm_children_mem hSclosed).right.left (hΔS hor) with ⟨hαS, hβS⟩
    by_contra hnor
    push Not at hnor
    have h1 := ipc_deduct_mp (hΔmax α hαS hnor.left)
    have h2 := ipc_deduct_mp (hΔmax β hβS hnor.right)
    exact hΔnot (.mp (.mp (.mp (.orElim α β χ) h1) h2) (.ax (Finset.mem_toList.mpr hor)))

/-- S. A. Kripke's soundness, completeness, and explicit bounded `< 2 ^ |ipcSubforms|`
finite-poset-model property (1965, `iff`, exact locator not verified offline). -/
theorem ipc_kripke_fmp_completeness_iff (φ : Proposition ℕ) :
    IPCProvable [] φ ↔
      ∀ (m : ℕ), 1 ≤ m → m < 2 ^ (ipcSubforms φ).card →
        ∀ (M : FinPosetKripke m) (w : Fin m), ipcKripkeForces M w φ = true := by
  constructor
  · intro h m _ _ M w
    exact ipcKripkeForces_sound M w h (fun _ hm => (List.not_mem_nil hm).elim)
  · intro hsem
    by_contra hnot
    classical
    let S : Finset (Proposition ℕ) := ipcSubforms φ
    have hSclosed : ∀ ψ ∈ S, ipcSubforms ψ ⊆ S := fun _ hψ => ipcSubforms_subset_of_mem hψ
    let Mfalse1 : FinPosetKripke 1 :=
      { leRel := fun _ _ => true
        val := fun _ _ => false
        refl := fun _ => rfl
        trans := fun _ _ _ _ _ => rfl
        antisymm := fun u v _ _ => Fin.ext (by have := u.isLt; have := v.isLt; omega)
        monotone_val := fun _ _ _ _ h => h }
    have hcompound : ∀ (T : Finset (Proposition ℕ)), T ⊆ S → ¬ IsSPrime S T → False := by
      intro T hTS hTnot
      let W : Finset (Finset (Proposition ℕ)) := S.powerset.filter (IsSPrime S)
      have hnotEmpty : ¬ IPCProvable (∅ : Finset (Proposition ℕ)).toList φ := by
        simpa only [Finset.toList_empty] using hnot
      rcases exists_sPrime_avoiding hSclosed (Finset.empty_subset S) hnotEmpty with
        ⟨Δ₀, hΔ₀prime, _, hΔ₀not⟩
      have hΔ₀W : Δ₀ ∈ W :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ₀prime.left, hΔ₀prime⟩
      have hm_pos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨Δ₀, hΔ₀W⟩
      have hTnotW : T ∉ W := fun hTW => hTnot (Finset.mem_filter.mp hTW).right
      have hssub : W ⊂ S.powerset :=
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          ⟨T, Finset.mem_powerset.mpr hTS, hTnotW⟩
      have hm_lt : W.card < 2 ^ S.card :=
        (Finset.card_lt_card hssub).trans_eq (Finset.card_powerset S)
      let e : {Δ : Finset (Proposition ℕ) // Δ ∈ W} ≃ Fin W.card :=
        Fintype.equivFinOfCardEq (Fintype.card_coe W)
      let M : FinPosetKripke W.card :=
        { leRel := fun i j => decide ((e.symm i).val ⊆ (e.symm j).val)
          val := fun i p => decide (.atom p ∈ (e.symm i).val)
          refl := fun _ => decide_eq_true (Finset.Subset.refl _)
          trans := fun _ _ _ hij hjk =>
            decide_eq_true ((of_decide_eq_true hij).trans (of_decide_eq_true hjk))
          antisymm := fun _ _ hij hji => by
            apply e.symm.injective
            exact Subtype.ext (Finset.Subset.antisymm (of_decide_eq_true hij)
              (of_decide_eq_true hji))
          monotone_val := fun _ _ _ hij hi =>
            decide_eq_true ((of_decide_eq_true hij) (of_decide_eq_true hi)) }
      have htruth : ∀ (ψ : Proposition ℕ), ψ ∈ S → ∀ (i : Fin W.card),
          ipcKripkeForces M i ψ = true ↔ ψ ∈ (e.symm i).val := by
        intro ψ
        induction ψ with
        | atom _ =>
          intro _ i
          simp only [ipcKripkeForces, M, decide_eq_true_eq]
        | falsum =>
          intro _ i
          rcases (Finset.mem_filter.mp (e.symm i).property).right with ⟨_, hcons, _, _⟩
          constructor
          · intro h; cases h
          · intro h; exact (hcons (.ax (Finset.mem_toList.mpr h))).elim
        | and a b iha ihb =>
          intro hab i
          rcases (ipcForm_children_mem hSclosed).left hab with ⟨haS, hbS⟩
          rcases (Finset.mem_filter.mp (e.symm i).property).right with ⟨_, _, hded, _⟩
          simp only [ipcKripkeForces, Bool.and_eq_true, iha haS i, ihb hbS i]
          constructor
          · rintro ⟨ha, hb⟩
            exact hded (.and a b) hab
              (.mp (.mp (.andIntro a b) (.ax (Finset.mem_toList.mpr ha)))
                (.ax (Finset.mem_toList.mpr hb)))
          · intro h
            exact ⟨hded a haS (.mp (.andElimL a b) (.ax (Finset.mem_toList.mpr h))),
              hded b hbS (.mp (.andElimR a b) (.ax (Finset.mem_toList.mpr h)))⟩
        | or a b iha ihb =>
          intro hab i
          rcases (ipcForm_children_mem hSclosed).right.left hab with ⟨haS, hbS⟩
          rcases (Finset.mem_filter.mp (e.symm i).property).right with ⟨_, _, hded, hdisj⟩
          simp only [ipcKripkeForces, Bool.or_eq_true, iha haS i, ihb hbS i]
          constructor
          · rintro (ha | hb)
            · exact hded (.or a b) hab (.mp (.orIntroL a b) (.ax (Finset.mem_toList.mpr ha)))
            · exact hded (.or a b) hab (.mp (.orIntroR a b) (.ax (Finset.mem_toList.mpr hb)))
          · exact hdisj a b
        | imp a b iha ihb =>
          intro hab i
          rcases (ipcForm_children_mem hSclosed).right.right hab with ⟨haS, hbS⟩
          rcases (Finset.mem_filter.mp (e.symm i).property).right with ⟨hsubS, _, hded, _⟩
          rw [ipcKripkeForces, decide_eq_true_eq]
          constructor
          · intro hfor
            by_contra hnotmem
            have hnotimp : ¬ IPCProvable (e.symm i).val.toList (.imp a b) :=
              fun hp => hnotmem (hded (.imp a b) hab hp)
            have hnotb : ¬ IPCProvable (insert a (e.symm i).val).toList b := by
              intro hp
              apply hnotimp
              apply ipc_deduct_mp
              refine ipc_weaken (fun η hη => ?_) hp
              rcases Finset.mem_insert.mp (Finset.mem_toList.mp hη) with rfl | hmem
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a (Finset.mem_toList.mpr hmem)
            rcases exists_sPrime_avoiding hSclosed
                (Finset.insert_subset haS hsubS) hnotb with
              ⟨Δ', hΔ'prime, hsub', hΔ'notb⟩
            have hΔ'W : Δ' ∈ W :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ'prime.left, hΔ'prime⟩
            let j : Fin W.card := e ⟨Δ', hΔ'W⟩
            have hle : M.leRel i j = true := by
              simp only [M, j, Equiv.symm_apply_apply, decide_eq_true_eq]
              exact (Finset.subset_insert a _).trans hsub'
            have hja : ipcKripkeForces M j a = true := by
              rw [iha haS j]
              simp only [j, Equiv.symm_apply_apply]
              exact hsub' (Finset.mem_insert_self a _)
            have hjb : ipcKripkeForces M j b = true := hfor j hle hja
            rw [ihb hbS j] at hjb
            simp only [j, Equiv.symm_apply_apply] at hjb
            exact hΔ'notb (.ax (Finset.mem_toList.mpr hjb))
          · intro hmem j hle hja
            have hsubij : (e.symm i).val ⊆ (e.symm j).val := of_decide_eq_true hle
            have hja' : a ∈ (e.symm j).val := (iha haS j).mp hja
            rcases (Finset.mem_filter.mp (e.symm j).property).right with ⟨_, _, hdedj, _⟩
            have hjb' : b ∈ (e.symm j).val :=
              hdedj b hbS
                (.mp (.ax (Finset.mem_toList.mpr (hsubij hmem)))
                  (.ax (Finset.mem_toList.mpr hja')))
            exact (ihb hbS j).mpr hjb'
      let i₀ : Fin W.card := e ⟨Δ₀, hΔ₀W⟩
      have htrue := hsem W.card hm_pos hm_lt M i₀
      have hmem := (htruth φ (mem_ipcSubforms_self φ) i₀).mp htrue
      simp only [i₀, Equiv.symm_apply_apply] at hmem
      exact hΔ₀not (.ax (Finset.mem_toList.mpr hmem))
    cases φ with
    | atom p =>
      have hlt : 1 < 2 ^ (ipcSubforms (.atom p)).card := by
        simp only [ipcSubforms, Finset.card_singleton]; decide
      have hf := hsem 1 (Nat.le_refl 1) hlt Mfalse1 0
      cases hf
    | falsum =>
      have hlt : 1 < 2 ^ (ipcSubforms .falsum).card := by decide
      have hf := hsem 1 (Nat.le_refl 1) hlt Mfalse1 0
      cases hf
    | and a b =>
      refine hcompound {.and a b} (Finset.singleton_subset_iff.mpr (mem_ipcSubforms_self _)) ?_
      rintro ⟨_, _, hded, _⟩
      have haS : a ∈ S := (mem_ipcSubforms_of_and (mem_ipcSubforms_self (.and a b))).left
      have haIn := hded a haS (.mp (.andElimL a b) (.ax (Finset.mem_toList.mpr
        (Finset.mem_singleton_self _))))
      have heq := Finset.mem_singleton.mp haIn
      have hsz := congrArg sizeOf heq
      simp only [Proposition.and.sizeOf_spec] at hsz
      omega
    | or a b =>
      refine hcompound {.or a b} (Finset.singleton_subset_iff.mpr (mem_ipcSubforms_self _)) ?_
      rintro ⟨_, _, _, hdisj⟩
      rcases hdisj a b (Finset.mem_singleton_self _) with haIn | hbIn
      · have hsz := congrArg sizeOf (Finset.mem_singleton.mp haIn)
        simp only [Proposition.or.sizeOf_spec] at hsz
        omega
      · have hsz := congrArg sizeOf (Finset.mem_singleton.mp hbIn)
        simp only [Proposition.or.sizeOf_spec] at hsz
        omega
    | imp a b =>
      by_cases hab : a = b
      · subst hab; exact hnot (ipc_imp_self [] a)
      · have haS : a ∈ S := (mem_ipcSubforms_of_imp (mem_ipcSubforms_self (.imp a b))).left
        have hbS : b ∈ S := (mem_ipcSubforms_of_imp (mem_ipcSubforms_self (.imp a b))).right
        refine hcompound {a, .imp a b}
          (Finset.insert_subset haS (Finset.singleton_subset_iff.mpr (mem_ipcSubforms_self _))) ?_
        rintro ⟨_, _, hded, _⟩
        have hbIn := hded b hbS
          (.mp (.ax (Finset.mem_toList.mpr
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
            (.ax (Finset.mem_toList.mpr (Finset.mem_insert_self _ _))))
        rcases Finset.mem_insert.mp hbIn with hba | hbe
        · exact hab hba.symm
        · have hsz := congrArg sizeOf (Finset.mem_singleton.mp hbe)
          simp only [Proposition.imp.sizeOf_spec] at hsz
          omega

/-! #### Bitmask encoding and variable-list indexing (shared by `ipcDecideBool` & `s4DecideBool`) -/

private theorem mem_foldr_insertUnique (xs ys : List ℕ) (z : ℕ) :
    z ∈ xs.foldr (fun x acc => if acc.contains x then acc else x :: acc) ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing z with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons]
    by_cases hc : (t.foldr (fun x acc => if acc.contains x then acc else x :: acc) ys).contains a
    · simp only [hc, ↓reduceIte, ih]
      have ha : a ∈ t ∨ a ∈ ys := (ih a).mp (List.contains_iff_mem.mp hc)
      constructor
      · intro h; exact h.elim (fun ht => Or.inl (Or.inr ht)) Or.inr
      · rintro ((rfl | ht) | hy)
        · exact ha
        · exact Or.inl ht
        · exact Or.inr hy
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      tauto

/-- Computable duplicate-free list of propositional variable indices occurring in a
`Proposition ℕ` (used by `ipcDecideBool` for compressed valuation bitmasks). -/
@[expose] def ipcVarList : Proposition ℕ → List ℕ
  | .atom p => [p]
  | .falsum => []
  | .and φ ψ => (ipcVarList φ).foldr
      (fun x acc => if acc.contains x then acc else x :: acc) (ipcVarList ψ)
  | .or φ ψ => (ipcVarList φ).foldr
      (fun x acc => if acc.contains x then acc else x :: acc) (ipcVarList ψ)
  | .imp φ ψ => (ipcVarList φ).foldr
      (fun x acc => if acc.contains x then acc else x :: acc) (ipcVarList ψ)

private theorem mem_ipcVarList_iff (φ : Proposition ℕ) (p : ℕ) :
    p ∈ ipcVarList φ ↔ p ∈ ipcVars φ := by
  induction φ with
  | atom _ => simp only [ipcVarList, ipcVars, List.mem_singleton, Finset.mem_singleton]
  | falsum => simp only [ipcVarList, ipcVars, List.not_mem_nil, Finset.notMem_empty]
  | and _ _ iha ihb =>
    simp only [ipcVarList, ipcVars, mem_foldr_insertUnique, Finset.mem_union, iha, ihb]
  | or _ _ iha ihb =>
    simp only [ipcVarList, ipcVars, mem_foldr_insertUnique, Finset.mem_union, iha, ihb]
  | imp _ _ iha ihb =>
    simp only [ipcVarList, ipcVars, mem_foldr_insertUnique, Finset.mem_union, iha, ihb]

private theorem findIdx?_beq_spec (L : List ℕ) (x : ℕ) :
    (∀ j, L.findIdx? (· == x) = some j → j < L.length ∧ L.getD j 0 = x) ∧
    (x ∈ L → ∃ j, L.findIdx? (· == x) = some j) := by
  constructor
  · intro j hj
    rw [List.findIdx?_eq_some_iff_getElem] at hj
    rcases hj with ⟨hlt, hbeq, _⟩
    exact ⟨hlt, by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact beq_iff_eq.mp hbeq⟩
  · intro hmem
    have his : (L.findIdx? (· == x)).isSome = true := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      exact ⟨x, hmem, beq_self_eq_true x⟩
    exact Option.isSome_iff_exists.mp his

private theorem exists_bitmask_fin_grid {n k : ℕ} (f : Fin n → Fin k → Bool) :
    ∃ mask : Fin (2 ^ (n * k)),
      ∀ (i : Fin n) (j : Fin k), mask.val.testBit (i.val * k + j.val) = f i j := by
  have h1d : ∀ (N : ℕ) (g : Fin N → Bool),
      ∃ m : ℕ, m < 2 ^ N ∧ ∀ t : Fin N, m.testBit t.val = g t := by
    intro N
    induction N with
    | zero =>
      intro g
      exact ⟨0, by omega, fun t => Fin.elim0 t⟩
    | succ r ih =>
      intro g
      rcases ih (fun t : Fin r => g t.castSucc) with ⟨m, hm, hbits⟩
      let bit : ℕ := if g (Fin.last r) then 2 ^ r else 0
      refine ⟨m + bit, ?_, ?_⟩
      · have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
          rw [Nat.pow_succ, Nat.mul_two]
        cases hlast : g (Fin.last r)
        · simp only [bit, hlast, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [bit, hlast, ↓reduceIte]; omega
      · intro t
        by_cases hlt : t.val < r
        · have hadd : (m + bit).testBit t.val = m.testBit t.val := by
            cases hlast : g (Fin.last r)
            · simp only [bit, hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            · simp only [bit, hlast, ↓reduceIte]
              rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]
          rw [hadd]
          exact hbits ⟨t.val, hlt⟩
        · have hteq : t = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hteq
          have hm0 : m.testBit r = false := Nat.testBit_lt_two_pow hm
          cases hlast : g (Fin.last r)
          · simp only [bit, hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Fin.val_last, hm0]
          · simp only [bit, hlast, ↓reduceIte, Fin.val_last]
            rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hm0, Bool.not_false]
  let g : Fin (n * k) → Bool := fun idx =>
    if hk : k = 0 then false
    else f ⟨idx.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n k))⟩
           ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩
  rcases h1d (n * k) g with ⟨m, hm, hbits⟩
  refine ⟨⟨m, hm⟩, fun i j => ?_⟩
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hlt : i.val * k + j.val < n * k := by
    calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * k := Nat.mul_le_mul_right k i.isLt
  have hbit := hbits ⟨i.val * k + j.val, hlt⟩
  simp only [g, hk, ↓reduceDIte] at hbit
  have hdiv : (i.val * k + j.val) / k = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt j.isLt,
      Nat.add_zero]
  have hmod : (i.val * k + j.val) % k = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hi_eq : (⟨(i.val * k + j.val) / k,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm n k))⟩ : Fin n) = i :=
    Fin.ext hdiv
  have hj_eq : (⟨(i.val * k + j.val) % k,
      Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩ : Fin k) = j :=
    Fin.ext hmod
  rw [hi_eq, hj_eq] at hbit
  exact hbit

private theorem exists_preorder_masks {n : ℕ} (rel : Fin n → Fin n → Bool)
    (val : Fin n → ℕ → Bool) (vars : List ℕ)
    (hrefl : ∀ w : Fin n, rel w w = true)
    (htrans : ∀ u v w : Fin n, rel u v = true → rel v w = true → rel u w = true) :
    ∃ (relMask : Fin (2 ^ (n * n))) (valMask : Fin (2 ^ (n * vars.length))),
      (fun u v : Fin n => relMask.val.testBit (u.val * n + v.val)) = rel ∧
      (∀ w : Fin n, relMask.val.testBit (w.val * n + w.val) = true) ∧
      (∀ u v w : Fin n, relMask.val.testBit (u.val * n + v.val) = true →
        relMask.val.testBit (v.val * n + w.val) = true →
        relMask.val.testBit (u.val * n + w.val) = true) ∧
      (∀ (u : Fin n) (j : Fin vars.length),
        valMask.val.testBit (u.val * vars.length + j.val) = val u (vars.getD j.val 0)) ∧
      (∀ (u : Fin n) (p : ℕ), p ∈ vars →
        (match vars.findIdx? (· == p) with
         | some j => valMask.val.testBit (u.val * vars.length + j)
         | none => false) = val u p) := by
  rcases exists_bitmask_fin_grid rel with ⟨relMask, hrel⟩
  rcases exists_bitmask_fin_grid
      (fun (u : Fin n) (j : Fin vars.length) => val u (vars.getD j.val 0)) with
    ⟨valMask, hval⟩
  refine ⟨relMask, valMask, funext fun u => funext fun v => hrel u v,
    fun w => by rw [hrel w w]; exact hrefl w,
    fun u v w huv hvw => by
      rw [hrel u v] at huv; rw [hrel v w] at hvw; rw [hrel u w]; exact htrans u v w huv hvw,
    hval, fun u p hp => ?_⟩
  rcases (findIdx?_beq_spec vars p).right hp with ⟨j, hj⟩
  rcases (findIdx?_beq_spec vars p).left j hj with ⟨hjlt, hget⟩
  rw [hj]
  simpa only [hget] using hval u ⟨j, hjlt⟩

/-- Computable Boolean decision function for `IPCProvable [] φ` via exhaustive finite-poset Kripke
model checking over `< 2 ^ (ipcSubforms φ).card` worlds, with valuations compressed to
`Fin (ipcVarList φ).length` (`= (ipcVars φ).card` distinct variables).

Note on complexity: this is a brute-force finite-model-property decision procedure enumerating up to
`2 ^ (n² + n · |ipcVars φ|)` bitmasks per world count `n < 2 ^ |ipcSubforms φ|` (worst-case
`O(2 ^ (4 ^ |ipcSubforms φ|))`), intended for decidability proofs and tiny formulas rather than
kernel evaluation on large formulas. -/
@[expose] def ipcDecideBool (φ : Proposition ℕ) : Bool :=
  let vars := ipcVarList φ
  let k := vars.length
  decide (∀ m : Fin (2 ^ (ipcSubforms φ).card - 1),
    let n := m.val + 1
    ∀ relMask : Fin (2 ^ (n * n)),
      let leRel : Fin n → Fin n → Bool := fun u v => relMask.val.testBit (u.val * n + v.val)
      ∀ (hrefl : ∀ w : Fin n, leRel w w = true)
        (htrans : ∀ u v w : Fin n, leRel u v = true → leRel v w = true → leRel u w = true)
        (hanti : ∀ u v : Fin n, leRel u v = true → leRel v u = true → u = v),
      ∀ valMask : Fin (2 ^ (n * k)),
        ∀ (hmonoFin : ∀ (u v : Fin n) (j : Fin k),
          leRel u v = true →
          valMask.val.testBit (u.val * k + j.val) = true →
          valMask.val.testBit (v.val * k + j.val) = true),
        let val : Fin n → ℕ → Bool := fun u p =>
          match vars.findIdx? (· == p) with
          | some j => valMask.val.testBit (u.val * k + j)
          | none => false
        let hmono : ∀ (u v : Fin n) (p : ℕ), leRel u v = true → val u p = true → val v p = true :=
          fun u v p huv hup => by
            dsimp only [val] at hup ⊢
            cases hidx : vars.findIdx? (· == p) with
            | none => rw [hidx] at hup; cases hup
            | some j =>
              rw [hidx] at hup
              exact hmonoFin u v ⟨j, (List.findIdx?_eq_some_iff_getElem.mp hidx).1⟩ huv hup
        ∀ w : Fin n,
          ipcKripkeForces ⟨leRel, val, hrefl, htrans, hanti, hmono⟩ w φ = true)

private theorem ipcKripkeForces_congr_val {m : ℕ} (M₁ M₂ : FinPosetKripke m)
    (hrel : M₁.leRel = M₂.leRel) (φ : Proposition ℕ)
    (hval : ∀ (u : Fin m) (p : ℕ), p ∈ ipcVars φ → M₁.val u p = M₂.val u p)
    (w : Fin m) : ipcKripkeForces M₁ w φ = ipcKripkeForces M₂ w φ := by
  induction φ generalizing w with
  | atom p => exact hval w p (Finset.mem_singleton_self p)
  | falsum => rfl
  | and _ _ iha ihb =>
    simp only [ipcKripkeForces]
    rw [iha (fun u p hp => hval u p (Finset.mem_union_left _ hp)) w,
      ihb (fun u p hp => hval u p (Finset.mem_union_right _ hp)) w]
  | or _ _ iha ihb =>
    simp only [ipcKripkeForces]
    rw [iha (fun u p hp => hval u p (Finset.mem_union_left _ hp)) w,
      ihb (fun u p hp => hval u p (Finset.mem_union_right _ hp)) w]
  | imp _ _ iha ihb =>
    rw [ipcKripkeForces, ipcKripkeForces, decide_eq_decide]
    refine forall_congr' fun v => ?_
    rw [hrel, iha (fun u p hp => hval u p (Finset.mem_union_left _ hp)) v,
      ihb (fun u p hp => hval u p (Finset.mem_union_right _ hp)) v]

/-- Exact soundness and completeness of the computable decision procedure `ipcDecideBool`. -/
theorem ipcDecideBool_eq_true_iff (φ : Proposition ℕ) :
    ipcDecideBool φ = true ↔ IPCProvable [] φ := by
  rw [ipc_kripke_fmp_completeness_iff φ, ipcDecideBool, decide_eq_true_eq]
  let vars := ipcVarList φ
  let k := vars.length
  constructor
  · intro h m hm1 hm2 M w
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    let m' : Fin (2 ^ (ipcSubforms φ).card - 1) := ⟨r, by omega⟩
    rcases exists_preorder_masks M.leRel M.val vars M.refl M.trans with
      ⟨relMask, valMask, hrelFun, hrefl, htrans, hvalBit, hvalEq⟩
    have hanti : ∀ x y : Fin (r + 1),
        relMask.val.testBit (x.val * (r + 1) + y.val) = true →
        relMask.val.testBit (y.val * (r + 1) + x.val) = true → x = y := fun x y hxy hyx => by
      have hxy' : M.leRel x y = true := by rw [← hrelFun]; exact hxy
      have hyx' : M.leRel y x = true := by rw [← hrelFun]; exact hyx
      exact M.antisymm x y hxy' hyx'
    have hmonoFin : ∀ (x y : Fin (r + 1)) (j : Fin k),
        relMask.val.testBit (x.val * (r + 1) + y.val) = true →
        valMask.val.testBit (x.val * k + j.val) = true →
        valMask.val.testBit (y.val * k + j.val) = true := fun x y j hxy hx => by
      have hxy' : M.leRel x y = true := by rw [← hrelFun]; exact hxy
      rw [hvalBit x j] at hx; rw [hvalBit y j]
      exact M.monotone_val x y (vars.getD j.val 0) hxy' hx
    rw [← h m' relMask hrefl htrans hanti valMask hmonoFin w]
    exact (ipcKripkeForces_congr_val _ M hrelFun φ
      (fun u p hp => hvalEq u p ((mem_ipcVarList_iff φ p).mpr hp)) w).symm
  · intro h m
    dsimp only
    intro relMask hrefl htrans hanti valMask hmonoFin w
    have hpow : 1 ≤ 2 ^ (ipcSubforms φ).card := Nat.one_le_two_pow
    exact h (m.val + 1) (Nat.succ_pos m.val) (by have := m.isLt; omega) _ w

/-- Computable `Decidable` instance for intuitionistic theoremhood `IPCProvable [] φ` backed by
`ipcDecideBool` (worst-case doubly exponential in `|ipcSubforms φ|`; intended for decidability
proofs and tiny formulas). -/
instance instDecidableIPCProvableNil (φ : Proposition ℕ) : Decidable (IPCProvable [] φ) :=
  decidable_of_iff (ipcDecideBool φ = true) (ipcDecideBool_eq_true_iff φ)

private def twoWorldChain (p : ℕ) : FinPosetKripke 2 where
  leRel := fun u v => decide (u.val ≤ v.val)
  val := fun u r => decide (u.val = 1 ∧ r = p)
  refl := fun _ => decide_eq_true (Nat.le_refl _)
  trans := fun _ _ _ huv hvw =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true huv) (of_decide_eq_true hvw))
  antisymm := fun _ _ huv hvu =>
    Fin.ext (Nat.le_antisymm (of_decide_eq_true huv) (of_decide_eq_true hvu))
  monotone_val := fun u v r huv hu => by
    have hle := of_decide_eq_true huv
    rcases of_decide_eq_true hu with ⟨hu1, hrp⟩
    exact decide_eq_true ⟨by omega, hrp⟩

private def threeWorldFork (p q : ℕ) : FinPosetKripke 3 where
  leRel := fun u v => decide (u.val = 0 ∨ u = v)
  val := fun u r => decide ((u.val = 1 ∧ r = p) ∨ (u.val = 2 ∧ r = q))
  refl := fun _ => decide_eq_true (Or.inr rfl)
  trans := fun _ _ _ huv hvw => by
    rcases of_decide_eq_true huv with h0 | rfl
    · exact decide_eq_true (Or.inl h0)
    · exact hvw
  antisymm := fun _ _ huv hvu => by
    rcases of_decide_eq_true huv with hu0 | rfl
    · rcases of_decide_eq_true hvu with hv0 | hEq
      · exact Fin.ext (hu0.trans hv0.symm)
      · exact hEq.symm
    · rfl
  monotone_val := fun _ _ _ huv hu => by
    rcases of_decide_eq_true huv with hu0 | rfl
    · rcases of_decide_eq_true hu with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    · exact hu

/-- Unprovability of the law of excluded middle `p ∨ ¬p` in `IPC`. -/
theorem ipc_not_provable_lem (p : ℕ) :
    ¬ IPCProvable [] (Proposition.or (.atom p) (Proposition.atom p).neg) := by
  intro h
  have hf := ipcKripkeForces_sound (twoWorldChain p) 0 h (fun _ hm => (List.not_mem_nil hm).elim)
  have hp0 : ipcKripkeForces (twoWorldChain p) 0 (.atom p) = false := by
    simp only [ipcKripkeForces, twoWorldChain, Fin.val_zero, zero_ne_one, false_and, decide_false]
  have hnp0 : ipcKripkeForces (twoWorldChain p) 0 (Proposition.atom p).neg = false := by
    rw [Proposition.neg, ipcKripkeForces, decide_eq_false_iff_not]
    intro himp
    have hle : (twoWorldChain p).leRel 0 1 = true :=
      decide_eq_true (by simp only [Fin.val_zero, Fin.val_one]; omega)
    have hp1 : ipcKripkeForces (twoWorldChain p) 1 (.atom p) = true := by
      simp only [ipcKripkeForces, twoWorldChain, Fin.val_one, and_self, decide_true]
    have hc := himp 1 hle hp1
    cases hc
  rw [ipcKripkeForces, hp0, hnp0] at hf
  cases hf

/-- Unprovability of double-negation elimination `¬¬p → p` in `IPC`. -/
theorem ipc_not_provable_dne (p : ℕ) :
    ¬ IPCProvable [] (Proposition.imp (ipcDneg (.atom p)) (.atom p)) := by
  intro h
  have hf := ipcKripkeForces_sound (twoWorldChain p) 0 h (fun _ hm => (List.not_mem_nil hm).elim)
  rw [ipcKripkeForces, decide_eq_true_eq] at hf
  have hp1 : ipcKripkeForces (twoWorldChain p) 1 (.atom p) = true := by
    simp only [ipcKripkeForces, twoWorldChain, Fin.val_one, and_self, decide_true]
  have hnnp0 : ipcKripkeForces (twoWorldChain p) 0 (ipcDneg (.atom p)) = true := by
    rw [ipcDneg, Proposition.neg, ipcKripkeForces, decide_eq_true_eq]
    intro v _ hv
    rw [Proposition.neg, ipcKripkeForces, decide_eq_true_eq] at hv
    have hv1 : (twoWorldChain p).leRel v 1 = true := by
      simp only [twoWorldChain, decide_eq_true_eq]; omega
    exact hv 1 hv1 hp1
  have hc := hf 0 ((twoWorldChain p).refl 0) hnnp0
  simp only [ipcKripkeForces, twoWorldChain, Fin.val_zero, zero_ne_one, false_and,
    decide_false] at hc
  cases hc

/-- Unprovability of Peirce's law `((p → q) → p) → p` in `IPC` for distinct atoms `p ≠ q`. -/
theorem ipc_not_provable_peirce {p q : ℕ} (hpq : p ≠ q) :
    ¬ IPCProvable [] (Proposition.imp
      (.imp (.imp (.atom p) (.atom q)) (.atom p)) (.atom p)) := by
  intro h
  have hf := ipcKripkeForces_sound (twoWorldChain p) 0 h (fun _ hm => (List.not_mem_nil hm).elim)
  rw [ipcKripkeForces, decide_eq_true_eq] at hf
  have hp1 : ipcKripkeForces (twoWorldChain p) 1 (.atom p) = true := by
    simp only [ipcKripkeForces, twoWorldChain, Fin.val_one, and_self, decide_true]
  have hq1 : ipcKripkeForces (twoWorldChain p) 1 (.atom q) = false := by
    simp only [ipcKripkeForces, twoWorldChain, Fin.val_one, true_and, decide_eq_false_iff_not]
    exact hpq.symm
  have hpq0 : ipcKripkeForces (twoWorldChain p) 0 (.imp (.atom p) (.atom q)) = false := by
    rw [ipcKripkeForces, decide_eq_false_iff_not]
    intro himp
    have hle : (twoWorldChain p).leRel 0 1 = true :=
      decide_eq_true (by simp only [Fin.val_zero, Fin.val_one]; omega)
    have hc := himp 1 hle hp1
    rw [hq1] at hc
    cases hc
  have hpqp0 : ipcKripkeForces (twoWorldChain p) 0
      (.imp (.imp (.atom p) (.atom q)) (.atom p)) = true := by
    rw [ipcKripkeForces, decide_eq_true_eq]
    intro v _ hv
    fin_cases v
    · change ipcKripkeForces (twoWorldChain p) 0 (.imp (.atom p) (.atom q)) = true at hv
      rw [hpq0] at hv; cases hv
    · exact hp1
  have hc := hf 0 ((twoWorldChain p).refl 0) hpqp0
  simp only [ipcKripkeForces, twoWorldChain, Fin.val_zero, zero_ne_one, false_and,
    decide_false] at hc
  cases hc

/-- Unprovability of M. Dummett's (1959, exact locator not verified offline) linearity law
`(p → q) ∨ (q → p)` in `IPC` for distinct atoms `p ≠ q`. -/
theorem ipc_not_provable_dummett {p q : ℕ} (hpq : p ≠ q) :
    ¬ IPCProvable [] (Proposition.or (.imp (.atom p) (.atom q)) (.imp (.atom q) (.atom p))) := by
  intro h
  have hf := ipcKripkeForces_sound (threeWorldFork p q) 0 h (fun _ hm => (List.not_mem_nil hm).elim)
  have hle01 : (threeWorldFork p q).leRel 0 1 = true := decide_eq_true (Or.inl rfl)
  have hle02 : (threeWorldFork p q).leRel 0 2 = true := decide_eq_true (Or.inl rfl)
  have hp1 : ipcKripkeForces (threeWorldFork p q) 1 (.atom p) = true := by
    simp only [ipcKripkeForces, threeWorldFork, Fin.val_one, and_self, true_or, decide_true]
  have hq1 : ipcKripkeForces (threeWorldFork p q) 1 (.atom q) = false := by
    simp only [ipcKripkeForces, threeWorldFork, Fin.val_one, true_and, OfNat.one_ne_ofNat,
      false_and, or_false, decide_eq_false_iff_not]
    exact hpq.symm
  have hp2 : ipcKripkeForces (threeWorldFork p q) 2 (.atom p) = false := by
    simp only [ipcKripkeForces, threeWorldFork, Fin.val_two, OfNat.ofNat_ne_one, false_and,
      true_and, false_or, decide_eq_false_iff_not]
    exact hpq
  have hq2 : ipcKripkeForces (threeWorldFork p q) 2 (.atom q) = true := by
    simp only [ipcKripkeForces, threeWorldFork, Fin.val_two, and_self, or_true, decide_true]
  rw [ipcKripkeForces, Bool.or_eq_true] at hf
  rcases hf with h1 | h2
  · rw [ipcKripkeForces, decide_eq_true_eq] at h1
    have hc := h1 1 hle01 hp1
    rw [hq1] at hc; cases hc
  · rw [ipcKripkeForces, decide_eq_true_eq] at h2
    have hc := h2 2 hle02 hq2
    rw [hp2] at hc; cases hc

/-- Unprovability of weak excluded middle `¬p ∨ ¬¬p` in `IPC`. -/
theorem ipc_not_provable_wem (p : ℕ) :
    ¬ IPCProvable [] (Proposition.or (Proposition.atom p).neg (ipcDneg (.atom p))) := by
  intro h
  have hf := ipcKripkeForces_sound (threeWorldFork p (p + 1)) 0 h
    (fun _ hm => (List.not_mem_nil hm).elim)
  have hle01 : (threeWorldFork p (p + 1)).leRel 0 1 = true := decide_eq_true (Or.inl rfl)
  have hle02 : (threeWorldFork p (p + 1)).leRel 0 2 = true := decide_eq_true (Or.inl rfl)
  have hp1 : ipcKripkeForces (threeWorldFork p (p + 1)) 1 (.atom p) = true := by
    simp only [ipcKripkeForces, threeWorldFork, Fin.val_one, and_self, true_or, decide_true]
  have hp2 : ipcKripkeForces (threeWorldFork p (p + 1)) 2 (.atom p) = false := by
    simp only [ipcKripkeForces, threeWorldFork, Fin.val_two, OfNat.ofNat_ne_one, false_and,
      true_and, false_or, decide_eq_false_iff_not]
    omega
  have hnp2 : ipcKripkeForces (threeWorldFork p (p + 1)) 2 (Proposition.atom p).neg = true := by
    rw [Proposition.neg, ipcKripkeForces, decide_eq_true_eq]
    intro v hv hvp
    fin_cases v
    · simp only [threeWorldFork, Fin.val_two, OfNat.ofNat_ne_zero, false_or,
        decide_eq_true_eq] at hv
      have h' := congrArg Fin.val hv; simp only [Fin.val_two] at h'; omega
    · simp only [threeWorldFork, Fin.val_two, OfNat.ofNat_ne_zero, false_or,
        decide_eq_true_eq] at hv
      have h' := congrArg Fin.val hv; simp only [Fin.val_two] at h'; omega
    · change ipcKripkeForces (threeWorldFork p (p + 1)) 2 (.atom p) = true at hvp
      rw [hp2] at hvp; cases hvp
  rw [ipcKripkeForces, Bool.or_eq_true] at hf
  rcases hf with h1 | h2
  · rw [Proposition.neg, ipcKripkeForces, decide_eq_true_eq] at h1
    have hc := h1 1 hle01 hp1
    cases hc
  · rw [ipcDneg, Proposition.neg, ipcKripkeForces, decide_eq_true_eq] at h2
    have hc := h2 2 hle02 hnp2
    cases hc

/-- Validity of Dummett's linearity axiom `(φ → ψ) ∨ (ψ → φ)` on every finite total (linear)
Kripke poset. -/
theorem ipcKripkeForces_dummett_of_linear {m : ℕ} (M : FinPosetKripke m)
    (hlin : ∀ u v : Fin m, M.leRel u v = true ∨ M.leRel v u = true)
    (φ ψ : Proposition ℕ) (w : Fin m) :
    ipcKripkeForces M w (.or (.imp φ ψ) (.imp ψ φ)) = true := by
  rw [ipcKripkeForces, Bool.or_eq_true, ipcKripkeForces, ipcKripkeForces,
    decide_eq_true_eq, decide_eq_true_eq]
  by_cases h1 : ∀ v : Fin m, M.leRel w v = true →
      ipcKripkeForces M v φ = true → ipcKripkeForces M v ψ = true
  · exact Or.inl h1
  · right
    push Not at h1
    rcases h1 with ⟨u, hwu, huφ, huψ⟩
    intro v hwv hvψ
    rcases hlin u v with huv | hvu
    · exact ipcKripkeForces_monotone M φ huv huφ
    · exact (huψ (ipcKripkeForces_monotone M ψ hvu hvψ)).elim

/-! #### Shared root-gluing helpers (used by both IPC and S4 root gluing) -/

private def glueEmb₁ {m₁ m₂ : ℕ} (x : Fin m₁) : Fin (1 + m₁ + m₂) :=
  ⟨1 + x.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.isLt 1) (Nat.le_add_right _ m₂)⟩

private def glueEmb₂ {m₁ m₂ : ℕ} (y : Fin m₂) : Fin (1 + m₁ + m₂) :=
  ⟨1 + m₁ + y.val, Nat.add_lt_add_left y.isLt (1 + m₁)⟩

private def glueRawRel {m₁ m₂ : ℕ} (r₁ : Fin m₁ → Fin m₁ → Bool) (r₂ : Fin m₂ → Fin m₂ → Bool)
    (u v : Fin (1 + m₁ + m₂)) : Bool :=
  if hu0 : u.val = 0 then true
  else if hu : u.val < 1 + m₁ then
    if hv0 : v.val = 0 then false
    else if hv : v.val < 1 + m₁ then
      r₁ ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩
    else false
  else
    if hv : 1 + m₁ ≤ v.val then
      r₂ ⟨u.val - (1 + m₁), by have := u.isLt; omega⟩
        ⟨v.val - (1 + m₁), by have := v.isLt; omega⟩
    else false

private def glueRawVal {m₁ m₂ : ℕ} (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool)
    (u : Fin (1 + m₁ + m₂)) (p : ℕ) : Bool :=
  if hu0 : u.val = 0 then false
  else if hu : u.val < 1 + m₁ then
    v₁ ⟨u.val - 1, by omega⟩ p
  else
    v₂ ⟨u.val - (1 + m₁), by have := u.isLt; omega⟩ p

private theorem glueRaw_branch1 {m₁ m₂ : ℕ} (r₁ : Fin m₁ → Fin m₁ → Bool)
    (r₂ : Fin m₂ → Fin m₂ → Bool) (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool) :
    (∀ (x : Fin m₁) (p : ℕ), glueRawVal v₁ v₂ (glueEmb₁ x) p = v₁ x p) ∧
    (∀ (x y : Fin m₁), glueRawRel r₁ r₂ (glueEmb₁ x) (glueEmb₁ y) = r₁ x y) ∧
    (∀ (x : Fin m₁) (v : Fin (1 + m₁ + m₂)),
      glueRawRel r₁ r₂ (glueEmb₁ x) v = true →
      ∃ y : Fin m₁, v = glueEmb₁ y ∧ r₁ x y = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x p
    have hx0 : ¬ (glueEmb₁ (m₂ := m₂) x).val = 0 := by simp only [glueEmb₁]; omega
    have hx1 : (glueEmb₁ (m₂ := m₂) x).val < 1 + m₁ := Nat.add_lt_add_left x.isLt 1
    simp only [glueRawVal, hx0, ↓reduceDIte, hx1]
    have hsub : (⟨(glueEmb₁ (m₂ := m₂) x).val - 1, by omega⟩ : Fin m₁) = x :=
      Fin.ext (by simp only [glueEmb₁]; omega)
    rw [hsub]
  · intro x y
    have hx0 : ¬ (glueEmb₁ (m₂ := m₂) x).val = 0 := by simp only [glueEmb₁]; omega
    have hx1 : (glueEmb₁ (m₂ := m₂) x).val < 1 + m₁ := Nat.add_lt_add_left x.isLt 1
    have hy0 : ¬ (glueEmb₁ (m₂ := m₂) y).val = 0 := by simp only [glueEmb₁]; omega
    have hy1 : (glueEmb₁ (m₂ := m₂) y).val < 1 + m₁ := Nat.add_lt_add_left y.isLt 1
    simp only [glueRawRel, hx0, ↓reduceDIte, hx1, hy0, hy1]
    have hxe : (⟨(glueEmb₁ (m₂ := m₂) x).val - 1, by omega⟩ : Fin m₁) = x :=
      Fin.ext (by simp only [glueEmb₁]; omega)
    have hye : (⟨(glueEmb₁ (m₂ := m₂) y).val - 1, by omega⟩ : Fin m₁) = y :=
      Fin.ext (by simp only [glueEmb₁]; omega)
    rw [hxe, hye]
  · intro x v hxv
    have hx0 : ¬ (glueEmb₁ (m₂ := m₂) x).val = 0 := by simp only [glueEmb₁]; omega
    have hx1 : (glueEmb₁ (m₂ := m₂) x).val < 1 + m₁ := Nat.add_lt_add_left x.isLt 1
    simp only [glueRawRel, hx0, ↓reduceDIte, hx1] at hxv
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceDIte] at hxv; cases hxv
    · by_cases hv1 : v.val < 1 + m₁
      · simp only [hv0, ↓reduceDIte, hv1] at hxv
        refine ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp only [glueEmb₁]; omega), ?_⟩
        have hxe : (⟨(glueEmb₁ (m₂ := m₂) x).val - 1, by omega⟩ : Fin m₁) = x :=
          Fin.ext (by simp only [glueEmb₁]; omega)
        rw [hxe] at hxv
        exact hxv
      · simp only [hv0, ↓reduceDIte, hv1] at hxv; cases hxv

private theorem glueRaw_branch2 {m₁ m₂ : ℕ} (r₁ : Fin m₁ → Fin m₁ → Bool)
    (r₂ : Fin m₂ → Fin m₂ → Bool) (v₁ : Fin m₁ → ℕ → Bool) (v₂ : Fin m₂ → ℕ → Bool) :
    (∀ (y : Fin m₂) (p : ℕ), glueRawVal v₁ v₂ (glueEmb₂ y) p = v₂ y p) ∧
    (∀ (y z : Fin m₂), glueRawRel r₁ r₂ (glueEmb₂ y) (glueEmb₂ z) = r₂ y z) ∧
    (∀ (y : Fin m₂) (v : Fin (1 + m₁ + m₂)),
      glueRawRel r₁ r₂ (glueEmb₂ y) v = true →
      ∃ z : Fin m₂, v = glueEmb₂ z ∧ r₂ y z = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y p
    have hy0 : ¬ (glueEmb₂ (m₁ := m₁) y).val = 0 := by simp only [glueEmb₂]; omega
    have hy1 : ¬ (glueEmb₂ (m₁ := m₁) y).val < 1 + m₁ := by simp only [glueEmb₂]; omega
    simp only [glueRawVal, hy0, ↓reduceDIte, hy1]
    have hsub : (⟨(glueEmb₂ (m₁ := m₁) y).val - (1 + m₁),
        by have := (glueEmb₂ (m₁ := m₁) y).isLt; omega⟩ : Fin m₂) = y :=
      Fin.ext (by simp only [glueEmb₂]; omega)
    rw [hsub]
  · intro y z
    have hy0 : ¬ (glueEmb₂ (m₁ := m₁) y).val = 0 := by simp only [glueEmb₂]; omega
    have hy1 : ¬ (glueEmb₂ (m₁ := m₁) y).val < 1 + m₁ := by simp only [glueEmb₂]; omega
    have hz2 : 1 + m₁ ≤ (glueEmb₂ (m₁ := m₁) z).val := Nat.le_add_right _ _
    simp only [glueRawRel, hy0, ↓reduceDIte, hy1, hz2]
    have hye : (⟨(glueEmb₂ (m₁ := m₁) y).val - (1 + m₁),
        by have := (glueEmb₂ (m₁ := m₁) y).isLt; omega⟩ : Fin m₂) = y :=
      Fin.ext (by simp only [glueEmb₂]; omega)
    have hze : (⟨(glueEmb₂ (m₁ := m₁) z).val - (1 + m₁),
        by have := (glueEmb₂ (m₁ := m₁) z).isLt; omega⟩ : Fin m₂) = z :=
      Fin.ext (by simp only [glueEmb₂]; omega)
    rw [hye, hze]
  · intro y v hyv
    have hy0 : ¬ (glueEmb₂ (m₁ := m₁) y).val = 0 := by simp only [glueEmb₂]; omega
    have hy1 : ¬ (glueEmb₂ (m₁ := m₁) y).val < 1 + m₁ := by simp only [glueEmb₂]; omega
    simp only [glueRawRel, hy0, ↓reduceDIte, hy1] at hyv
    by_cases hv2 : 1 + m₁ ≤ v.val
    · simp only [hv2, ↓reduceDIte] at hyv
      refine ⟨⟨v.val - (1 + m₁), by have := v.isLt; omega⟩,
        Fin.ext (by simp only [glueEmb₂]; omega), ?_⟩
      have hye : (⟨(glueEmb₂ (m₁ := m₁) y).val - (1 + m₁),
          by have := (glueEmb₂ (m₁ := m₁) y).isLt; omega⟩ : Fin m₂) = y :=
        Fin.ext (by simp only [glueEmb₂]; omega)
      rw [hye] at hyv
      exact hyv
    · simp only [hv2, ↓reduceDIte] at hyv; cases hyv

private theorem glueRaw_refl {m₁ m₂ : ℕ} {r₁ : Fin m₁ → Fin m₁ → Bool}
    {r₂ : Fin m₂ → Fin m₂ → Bool} (h₁ : ∀ w, r₁ w w = true) (h₂ : ∀ w, r₂ w w = true)
    (u : Fin (1 + m₁ + m₂)) : glueRawRel r₁ r₂ u u = true := by
  by_cases hu0 : u.val = 0
  · simp only [glueRawRel, hu0, ↓reduceDIte]
  · by_cases hu1 : u.val < 1 + m₁
    · simp only [glueRawRel, hu0, ↓reduceDIte, hu1, h₁]
    · have hu2 : 1 + m₁ ≤ u.val := by omega
      simp only [glueRawRel, hu0, ↓reduceDIte, hu1, hu2, h₂]

private theorem glueRaw_trans {m₁ m₂ : ℕ} {r₁ : Fin m₁ → Fin m₁ → Bool}
    {r₂ : Fin m₂ → Fin m₂ → Bool}
    (h₁ : ∀ u v w, r₁ u v = true → r₁ v w = true → r₁ u w = true)
    (h₂ : ∀ u v w, r₂ u v = true → r₂ v w = true → r₂ u w = true)
    (u v w : Fin (1 + m₁ + m₂)) (huv : glueRawRel r₁ r₂ u v = true)
    (hvw : glueRawRel r₁ r₂ v w = true) : glueRawRel r₁ r₂ u w = true := by
  by_cases hu0 : u.val = 0
  · simp only [glueRawRel, hu0, ↓reduceDIte]
  · by_cases hu1 : u.val < 1 + m₁
    · let x : Fin m₁ := ⟨u.val - 1, by omega⟩
      have hu_eq : u = glueEmb₁ x := Fin.ext (by simp only [glueEmb₁, x]; omega)
      rw [hu_eq] at huv ⊢
      rcases (glueRaw_branch1 r₁ r₂ (fun _ _ => false) (fun _ _ => false)).right.right x v huv
        with ⟨y, rfl, hxy⟩
      rcases (glueRaw_branch1 r₁ r₂ (fun _ _ => false) (fun _ _ => false)).right.right y w hvw
        with ⟨z, rfl, hyz⟩
      rw [(glueRaw_branch1 r₁ r₂ (fun _ _ => false) (fun _ _ => false)).right.left x z]
      exact h₁ x y z hxy hyz
    · let x : Fin m₂ := ⟨u.val - (1 + m₁), by have := u.isLt; omega⟩
      have hu_eq : u = glueEmb₂ x := Fin.ext (by simp only [glueEmb₂, x]; omega)
      rw [hu_eq] at huv ⊢
      rcases (glueRaw_branch2 r₁ r₂ (fun _ _ => false) (fun _ _ => false)).right.right x v huv
        with ⟨y, rfl, hxy⟩
      rcases (glueRaw_branch2 r₁ r₂ (fun _ _ => false) (fun _ _ => false)).right.right y w hvw
        with ⟨z, rfl, hyz⟩
      rw [(glueRaw_branch2 r₁ r₂ (fun _ _ => false) (fun _ _ => false)).right.left x z]
      exact h₂ x y z hxy hyz

/-- Glues two finite poset Kripke models `M₁` and `M₂` beneath a fresh bottom root world `0`
(`val 0 _ = false`), preserving each branch's forcing relation verbatim. -/
def gluePosetKripkeRoot {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) : FinPosetKripke (1 + m₁ + m₂) where
  leRel := glueRawRel M₁.leRel M₂.leRel
  val := glueRawVal M₁.val M₂.val
  refl := glueRaw_refl M₁.refl M₂.refl
  trans := glueRaw_trans M₁.trans M₂.trans
  antisymm u v huv hvu := by
    by_cases hu0 : u.val = 0
    · by_cases hv0 : v.val = 0
      · exact Fin.ext (hu0.trans hv0.symm)
      · by_cases hv1 : v.val < 1 + m₁
        · simp only [glueRawRel, hv0, ↓reduceDIte, hv1, hu0] at hvu; cases hvu
        · have hu2 : ¬ 1 + m₁ ≤ u.val := by omega
          simp only [glueRawRel, hv0, ↓reduceDIte, hv1, hu2] at hvu; cases hvu
    · by_cases hu1 : u.val < 1 + m₁
      · let x : Fin m₁ := ⟨u.val - 1, by omega⟩
        have hu_eq : u = glueEmb₁ x := Fin.ext (by simp only [glueEmb₁, x]; omega)
        rw [hu_eq] at huv hvu ⊢
        rcases (glueRaw_branch1 M₁.leRel M₂.leRel M₁.val M₂.val).right.right x v huv with
          ⟨y, rfl, hxy⟩
        rw [(glueRaw_branch1 M₁.leRel M₂.leRel M₁.val M₂.val).right.left y x] at hvu
        exact congrArg glueEmb₁ (M₁.antisymm x y hxy hvu)
      · let x : Fin m₂ := ⟨u.val - (1 + m₁), by have := u.isLt; omega⟩
        have hu_eq : u = glueEmb₂ x := Fin.ext (by simp only [glueEmb₂, x]; omega)
        rw [hu_eq] at huv hvu ⊢
        rcases (glueRaw_branch2 M₁.leRel M₂.leRel M₁.val M₂.val).right.right x v huv with
          ⟨y, rfl, hxy⟩
        rw [(glueRaw_branch2 M₁.leRel M₂.leRel M₁.val M₂.val).right.left y x] at hvu
        exact congrArg glueEmb₂ (M₂.antisymm x y hxy hvu)
  monotone_val u v p huv hup := by
    by_cases hu0 : u.val = 0
    · simp only [glueRawVal, hu0, ↓reduceDIte] at hup; cases hup
    · by_cases hu1 : u.val < 1 + m₁
      · let x : Fin m₁ := ⟨u.val - 1, by omega⟩
        have hu_eq : u = glueEmb₁ x := Fin.ext (by simp only [glueEmb₁, x]; omega)
        rw [hu_eq] at huv hup
        rcases (glueRaw_branch1 M₁.leRel M₂.leRel M₁.val M₂.val).right.right x v huv with
          ⟨y, rfl, hxy⟩
        rw [(glueRaw_branch1 M₁.leRel M₂.leRel M₁.val M₂.val).left x p] at hup
        rw [(glueRaw_branch1 M₁.leRel M₂.leRel M₁.val M₂.val).left y p]
        exact M₁.monotone_val x y p hxy hup
      · let x : Fin m₂ := ⟨u.val - (1 + m₁), by have := u.isLt; omega⟩
        have hu_eq : u = glueEmb₂ x := Fin.ext (by simp only [glueEmb₂, x]; omega)
        rw [hu_eq] at huv hup
        rcases (glueRaw_branch2 M₁.leRel M₂.leRel M₁.val M₂.val).right.right x v huv with
          ⟨y, rfl, hxy⟩
        rw [(glueRaw_branch2 M₁.leRel M₂.leRel M₁.val M₂.val).left x p] at hup
        rw [(glueRaw_branch2 M₁.leRel M₂.leRel M₁.val M₂.val).left y p]
        exact M₂.monotone_val x y p hxy hup

private theorem ipcKripkeForces_of_pMorphism {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (emb : Fin m₁ → Fin m₂)
    (hval : ∀ x p, M₂.val (emb x) p = M₁.val x p)
    (hforth : ∀ x y, M₂.leRel (emb x) (emb y) = M₁.leRel x y)
    (hback : ∀ x v, M₂.leRel (emb x) v = true → ∃ y, v = emb y ∧ M₁.leRel x y = true)
    (φ : Proposition ℕ) (x : Fin m₁) :
    ipcKripkeForces M₂ (emb x) φ = ipcKripkeForces M₁ x φ := by
  induction φ generalizing x with
  | atom p => exact hval x p
  | falsum => rfl
  | and _ _ iha ihb => simp only [ipcKripkeForces, iha x, ihb x]
  | or _ _ iha ihb => simp only [ipcKripkeForces, iha x, ihb x]
  | imp _ _ iha ihb =>
    rw [ipcKripkeForces, ipcKripkeForces, decide_eq_decide]
    constructor
    · intro h y hxy hya
      rw [← ihb y]
      exact h (emb y) (by rw [hforth x y]; exact hxy) (by rw [iha y]; exact hya)
    · intro h v hxv hva
      rcases hback x v hxv with ⟨y, rfl, hxy⟩
      rw [iha y] at hva
      rw [ihb y]
      exact h y hxy hva

/-- The fresh root world `0` of `gluePosetKripkeRoot M₁ M₂` lies below every world. -/
theorem gluePosetKripkeRoot_leRel_root {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (w : Fin (1 + m₁ + m₂)) :
    (gluePosetKripkeRoot M₁ M₂).leRel
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩ w = true := by
  simp only [gluePosetKripkeRoot, glueRawRel, ↓reduceDIte]

/-- The fresh root world `0` of `gluePosetKripkeRoot M₁ M₂` falsifies every atom. -/
theorem gluePosetKripkeRoot_val_root {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (p : ℕ) :
    (gluePosetKripkeRoot M₁ M₂).val
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩ p = false := by
  simp only [gluePosetKripkeRoot, glueRawVal, ↓reduceDIte]

/-- Exact forcing preservation on the left branch of `gluePosetKripkeRoot M₁ M₂`. -/
theorem gluePosetKripkeRoot_forces_left {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (w₁ : Fin m₁) (φ : Proposition ℕ) :
    ipcKripkeForces (gluePosetKripkeRoot M₁ M₂)
      ⟨1 + w₁.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left w₁.isLt 1) (Nat.le_add_right _ m₂)⟩ φ =
      ipcKripkeForces M₁ w₁ φ := by
  rcases glueRaw_branch1 M₁.leRel M₂.leRel M₁.val M₂.val with ⟨hv1, hr1, hb1⟩
  exact ipcKripkeForces_of_pMorphism M₁ (gluePosetKripkeRoot M₁ M₂) glueEmb₁ hv1 hr1 hb1 φ w₁

/-- Exact forcing preservation on the right branch of `gluePosetKripkeRoot M₁ M₂`. -/
theorem gluePosetKripkeRoot_forces_right {m₁ m₂ : ℕ} (M₁ : FinPosetKripke m₁)
    (M₂ : FinPosetKripke m₂) (w₂ : Fin m₂) (φ : Proposition ℕ) :
    ipcKripkeForces (gluePosetKripkeRoot M₁ M₂)
      ⟨1 + m₁ + w₂.val, Nat.add_lt_add_left w₂.isLt (1 + m₁)⟩ φ =
      ipcKripkeForces M₂ w₂ φ := by
  rcases glueRaw_branch2 M₁.leRel M₂.leRel M₁.val M₂.val with ⟨hv2, hr2, hb2⟩
  exact ipcKripkeForces_of_pMorphism M₂ (gluePosetKripkeRoot M₁ M₂) glueEmb₂ hv2 hr2 hb2 φ w₂

private theorem exists_ipc_countermodel_of_not_provable {φ : Proposition ℕ}
    (hnot : ¬ IPCProvable [] φ) :
    ∃ (m : ℕ) (M : FinPosetKripke m) (w : Fin m), ipcKripkeForces M w φ = false := by
  have hnotAll : ¬ ∀ (m : ℕ), 1 ≤ m → m < 2 ^ (ipcSubforms φ).card →
      ∀ (M : FinPosetKripke m) (w : Fin m), ipcKripkeForces M w φ = true :=
    fun hall => hnot ((ipc_kripke_fmp_completeness_iff φ).mpr hall)
  push Not at hnotAll
  rcases hnotAll with ⟨m, _, _, M, w, hne⟩
  exact ⟨m, M, w, Bool.eq_false_iff.mpr hne⟩

/-- K. Gödel (1932) and G. Gentzen's (1935, exact locators not verified offline) exact
intuitionistic disjunction property (`iff`). -/
theorem ipc_disjunction_property_iff (φ ψ : Proposition ℕ) :
    IPCProvable [] (.or φ ψ) ↔ IPCProvable [] φ ∨ IPCProvable [] ψ := by
  constructor
  · intro hor
    by_contra hnor
    push Not at hnor
    rcases exists_ipc_countermodel_of_not_provable hnor.left with ⟨m₁, M₁, w₁, hφf⟩
    rcases exists_ipc_countermodel_of_not_provable hnor.right with ⟨m₂, M₂, w₂, hψf⟩
    let G := gluePosetKripkeRoot M₁ M₂
    let root : Fin (1 + m₁ + m₂) :=
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩
    have hsound := ipcKripkeForces_sound G root hor (fun _ hm => (List.not_mem_nil hm).elim)
    simp only [ipcKripkeForces, Bool.or_eq_true] at hsound
    rcases hsound with hφr | hψr
    · have h1 := ipcKripkeForces_monotone G φ
        (gluePosetKripkeRoot_leRel_root M₁ M₂ (glueEmb₁ w₁)) hφr
      dsimp only [G, glueEmb₁] at h1
      rw [gluePosetKripkeRoot_forces_left M₁ M₂ w₁ φ, hφf] at h1
      cases h1
    · have h2 := ipcKripkeForces_monotone G ψ
        (gluePosetKripkeRoot_leRel_root M₁ M₂ (glueEmb₂ w₂)) hψr
      dsimp only [G, glueEmb₂] at h2
      rw [gluePosetKripkeRoot_forces_right M₁ M₂ w₂ ψ, hψf] at h2
      cases h2
  · rintro (hφ | hψ)
    · exact .mp (.orIntroL φ ψ) hφ
    · exact .mp (.orIntroR φ ψ) hψ

/-! ### 3. Modal logic `S4`, preorder Kripke FMP, & Gödel–McKinsey–Tarski embedding (`iff`) -/

/-- Formulas of propositional modal logic `S4` over atomic indices `ℕ`. -/
inductive S4Form : Type where
  /-- Propositional variable `p : ℕ`. -/
  | var : ℕ → S4Form
  /-- Falsum `⊥`. -/
  | bot : S4Form
  /-- Material implication `φ → ψ`. -/
  | imp : S4Form → S4Form → S4Form
  /-- Necessity modality `□φ`. -/
  | box : S4Form → S4Form
  deriving DecidableEq, Repr

/-- Defined classical negation `¬φ := φ → ⊥` in `S4`. -/
@[expose] def S4Form.s4Neg (φ : S4Form) : S4Form :=
  S4Form.imp φ S4Form.bot

/-- Defined classical conjunction `φ ∧ ψ := ¬(φ → ¬ψ)` in `S4`. -/
@[expose] def S4Form.s4And (φ ψ : S4Form) : S4Form :=
  (S4Form.imp φ ψ.s4Neg).s4Neg

/-- Defined classical disjunction `φ ∨ ψ := ¬φ → ψ` in `S4`. -/
@[expose] def S4Form.s4Or (φ ψ : S4Form) : S4Form :=
  S4Form.imp φ.s4Neg ψ

/-- Defined possibility modality `◇φ := ¬□¬φ` in `S4`. -/
@[expose] def S4Form.s4Dia (φ : S4Form) : S4Form :=
  (S4Form.box φ.s4Neg).s4Neg

/-- Finite set of all subformulas of an `S4Form`. -/
@[expose] def S4Form.s4Subforms : S4Form → Finset S4Form
  | .var p => {.var p}
  | .bot => {.bot}
  | .imp φ ψ => insert (.imp φ ψ) (φ.s4Subforms ∪ ψ.s4Subforms)
  | .box φ => insert (.box φ) φ.s4Subforms

/-- Hilbert-style derivability `Γ ⊢_S4 φ` for modal logic `S4` with local assumptions `Γ` and
necessitation restricted to theorems (`S4Provable [] φ`). -/
inductive S4Provable : List S4Form → S4Form → Prop where
  /-- Local assumption `φ ∈ Γ`. -/
  | ax {Γ : List S4Form} {φ : S4Form} : φ ∈ Γ → S4Provable Γ φ
  /-- Modus ponens. -/
  | mp {Γ : List S4Form} {φ ψ : S4Form} :
      S4Provable Γ (.imp φ ψ) → S4Provable Γ φ → S4Provable Γ ψ
  /-- Combinator `K : φ → ψ → φ`. -/
  | axK (Γ : List S4Form) (φ ψ : S4Form) : S4Provable Γ (.imp φ (.imp ψ φ))
  /-- Combinator `S : (φ → ψ → χ) → (φ → ψ) → φ → χ`. -/
  | axS (Γ : List S4Form) (φ ψ χ : S4Form) :
      S4Provable Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Classical double-negation elimination `¬¬φ → φ`. -/
  | dne (Γ : List S4Form) (φ : S4Form) : S4Provable Γ (.imp (φ.s4Neg).s4Neg φ)
  /-- Normal modal distribution axiom `K_□ : □(φ → ψ) → □φ → □ψ`. -/
  | axBoxK (Γ : List S4Form) (φ ψ : S4Form) :
      S4Provable Γ (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- Reflexivity axiom `T : □φ → φ`. -/
  | axT (Γ : List S4Form) (φ : S4Form) : S4Provable Γ (.imp (.box φ) φ)
  /-- Transitivity axiom `4 : □φ → □□φ`. -/
  | axFour (Γ : List S4Form) (φ : S4Form) : S4Provable Γ (.imp (.box φ) (.box (.box φ)))
  /-- Necessitation rule on theorems: `⊢_S4 φ` implies `Γ ⊢_S4 □φ`. -/
  | nec (Γ : List S4Form) {φ : S4Form} : S4Provable [] φ → S4Provable Γ (.box φ)

/-- Computable finite reflexive-transitive (preorder) Kripke model for modal logic `S4` on
`Fin m`. -/
structure FinS4Kripke (m : ℕ) where
  /-- Reflexive-transitive accessibility relation on `Fin m`. -/
  acc : Fin m → Fin m → Bool
  /-- Unrestricted Boolean valuation on `Fin m × ℕ`. -/
  val : Fin m → ℕ → Bool
  /-- Reflexivity of `acc` (validates `T : □φ → φ`). -/
  refl : ∀ w : Fin m, acc w w = true
  /-- Transitivity of `acc` (validates `4 : □φ → □□φ`). -/
  trans : ∀ u v w : Fin m, acc u v = true → acc v w = true → acc u w = true

/-- Computable modal forcing relation `M, w ⊨_S4 φ` on `FinS4Kripke m`. -/
@[expose] def s4KripkeForces {m : ℕ} (M : FinS4Kripke m) (w : Fin m) : S4Form → Bool
  | .var p => M.val w p
  | .bot => false
  | .imp φ ψ => (!s4KripkeForces M w φ) || s4KripkeForces M w ψ
  | .box φ => decide (∀ v : Fin m, M.acc w v = true → s4KripkeForces M v φ = true)

/-- Every modal formula belongs to its own subformula set `S4Form.s4Subforms φ`. -/
theorem mem_s4Subforms_self (φ : S4Form) : φ ∈ φ.s4Subforms := by
  cases φ <;> simp only [S4Form.s4Subforms, Finset.mem_singleton, Finset.mem_insert, true_or]

private theorem s4Form_subforms_subset_of_mem {φ ψ : S4Form} (h : ψ ∈ φ.s4Subforms) :
    ψ.s4Subforms ⊆ φ.s4Subforms := by
  induction φ with
  | var _ =>
    simp only [S4Form.s4Subforms, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | bot =>
    simp only [S4Form.s4Subforms, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | imp _ _ iha ihb =>
    simp only [S4Form.s4Subforms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box _ iha =>
    simp only [S4Form.s4Subforms, Finset.mem_insert] at h
    rcases h with rfl | ha
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_insert _ _)

private def IsS4Ax (φ : S4Form) : Prop :=
  (∃ a, φ = .imp a.s4Neg.s4Neg a) ∨
    (∃ a b, φ = .imp (.box (.imp a b)) (.imp (.box a) (.box b))) ∨
    (∃ a, φ = .imp (.box a) a) ∨
    (∃ a, φ = .imp (.box a) (.box (.box a))) ∨
    (∃ a, φ = .box a ∧ S4Provable [] a)

private theorem s4Provable_iff_hilbert {Γ : List S4Form} {φ : S4Form} :
    S4Provable Γ φ ↔ HilbertProv S4Form.imp IsS4Ax Γ φ := by
  constructor
  · intro h
    induction h with
    | ax hm => exact .ax hm
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axK _ a b => exact .axK a b
    | axS _ a b c => exact .axS a b c
    | dne _ a => exact .extra (.inl ⟨a, rfl⟩)
    | axBoxK _ a b => exact .extra (.inr (.inl ⟨a, b, rfl⟩))
    | axT _ a => exact .extra (.inr (.inr (.inl ⟨a, rfl⟩)))
    | axFour _ a => exact .extra (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))
    | @nec _ a ha _ => exact .extra (.inr (.inr (.inr (.inr ⟨a, rfl, ha⟩))))
  · intro h
    induction h with
    | ax hm => exact .ax hm
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axK a b => exact .axK _ a b
    | axS a b c => exact .axS _ a b c
    | extra ha =>
      rcases ha with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl, hp⟩
      · exact .dne _ a
      · exact .axBoxK _ a b
      · exact .axT _ a
      · exact .axFour _ a
      · exact .nec _ hp

/-- Local deduction theorem for modal logic `S4` (`S4Provable`). -/
theorem s4_deduction_iff (Γ : List S4Form) (φ ψ : S4Form) :
    S4Provable (φ :: Γ) ψ ↔ S4Provable Γ (.imp φ ψ) := by
  rw [s4Provable_iff_hilbert, s4Provable_iff_hilbert]
  exact hilbert_deduct_iff Γ φ ψ

private theorem s4_weaken {Γ Δ : List S4Form} {ψ : S4Form}
    (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : S4Provable Γ ψ) : S4Provable Δ ψ :=
  s4Provable_iff_hilbert.mpr (hilbert_weaken hsub (s4Provable_iff_hilbert.mp h))

private theorem s4_cut {Γ Δ : List S4Form} {ψ : S4Form}
    (hctx : ∀ θ ∈ Γ, S4Provable Δ θ) (h : S4Provable Γ ψ) : S4Provable Δ ψ :=
  s4Provable_iff_hilbert.mpr
    (hilbert_cut (fun θ hm => s4Provable_iff_hilbert.mp (hctx θ hm))
      (s4Provable_iff_hilbert.mp h))

private theorem s4_exFalso (Γ : List S4Form) (φ : S4Form) :
    S4Provable Γ (.imp .bot φ) := by
  apply (s4_deduction_iff Γ .bot φ).mp
  have hbot : S4Provable (.bot :: Γ) .bot := .ax List.mem_cons_self
  exact .mp (.dne _ φ) (.mp (.axK _ .bot φ.s4Neg) hbot)

private theorem s4_box_list_imp (L : List S4Form) (χ : S4Form) (h : S4Provable L χ) :
    S4Provable (L.map S4Form.box) (.box χ) := by
  induction L generalizing χ with
  | nil => exact .nec [] h
  | cons a tl ih =>
    have h1 := ih (.imp a χ) ((s4_deduction_iff tl a χ).mp h)
    have h2 := S4Provable.mp (.axBoxK _ a χ) h1
    exact (s4_deduction_iff (tl.map S4Form.box) (.box a) (.box χ)).mpr h2

private theorem s4_kripke_soundness {m : ℕ} (M : FinS4Kripke m) {Γ : List S4Form} {φ : S4Form}
    (hprov : S4Provable Γ φ) :
    ∀ w : Fin m, (∀ ψ ∈ Γ, s4KripkeForces M w ψ = true) → s4KripkeForces M w φ = true := by
  induction hprov with
  | ax hm => intro w hΓ; exact hΓ _ hm
  | mp _ _ ih₁ ih₂ =>
    intro w hΓ
    have h1 := ih₁ w hΓ
    have h2 := ih₂ w hΓ
    simp only [s4KripkeForces, h2, Bool.not_true, Bool.false_or] at h1
    exact h1
  | axK _ a b =>
    intro w _
    simp only [s4KripkeForces]
    cases s4KripkeForces M w a <;> cases s4KripkeForces M w b <;> rfl
  | axS _ a b c =>
    intro w _
    simp only [s4KripkeForces]
    cases s4KripkeForces M w a <;> cases s4KripkeForces M w b <;> cases s4KripkeForces M w c <;> rfl
  | dne _ a =>
    intro w _
    simp only [S4Form.s4Neg, s4KripkeForces]
    cases s4KripkeForces M w a <;> rfl
  | axBoxK _ a b =>
    intro w _
    rw [s4KripkeForces, Bool.or_eq_true, s4KripkeForces, Bool.or_eq_true, s4KripkeForces,
      s4KripkeForces, s4KripkeForces, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff,
      Bool.eq_false_iff, ne_eq, ne_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    by_cases h1 : ∀ v : Fin m, M.acc w v = true → s4KripkeForces M v (.imp a b) = true
    · right
      by_cases h2 : ∀ v : Fin m, M.acc w v = true → s4KripkeForces M v a = true
      · right
        intro v hwv
        have hab := h1 v hwv
        rw [s4KripkeForces, h2 v hwv] at hab
        simpa only [Bool.not_true, Bool.false_or] using hab
      · exact Or.inl h2
    · exact Or.inl h1
  | axT _ a =>
    intro w _
    simp only [s4KripkeForces, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      decide_eq_true_eq]
    by_cases h : ∀ v : Fin m, M.acc w v = true → s4KripkeForces M v a = true
    · exact Or.inr (h w (M.refl w))
    · exact Or.inl h
  | axFour _ a =>
    intro w _
    simp only [s4KripkeForces, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      decide_eq_true_eq]
    by_cases h : ∀ v : Fin m, M.acc w v = true → s4KripkeForces M v a = true
    · exact Or.inr (fun v hwv u hvu => h u (M.trans w v u hwv hvu))
    · exact Or.inl h
  | nec _ _ ih =>
    intro w _
    rw [s4KripkeForces, decide_eq_true_eq]
    exact fun v _ => ih v (fun _ hm => (List.not_mem_nil hm).elim)

private def glueS4KripkeRoot {m₁ m₂ : ℕ} (M₁ : FinS4Kripke m₁) (M₂ : FinS4Kripke m₂) :
    FinS4Kripke (1 + m₁ + m₂) where
  acc := glueRawRel M₁.acc M₂.acc
  val := glueRawVal M₁.val M₂.val
  refl := glueRaw_refl M₁.refl M₂.refl
  trans := glueRaw_trans M₁.trans M₂.trans

private theorem s4KripkeForces_of_pMorphism {m₁ m₂ : ℕ} (M₁ : FinS4Kripke m₁)
    (M₂ : FinS4Kripke m₂) (emb : Fin m₁ → Fin m₂)
    (hval : ∀ x p, M₂.val (emb x) p = M₁.val x p)
    (hforth : ∀ x y, M₂.acc (emb x) (emb y) = M₁.acc x y)
    (hback : ∀ x v, M₂.acc (emb x) v = true → ∃ y, v = emb y ∧ M₁.acc x y = true)
    (φ : S4Form) (x : Fin m₁) :
    s4KripkeForces M₂ (emb x) φ = s4KripkeForces M₁ x φ := by
  induction φ generalizing x with
  | var p => exact hval x p
  | bot => rfl
  | imp _ _ iha ihb => simp only [s4KripkeForces, iha x, ihb x]
  | box _ iha =>
    rw [s4KripkeForces, s4KripkeForces, decide_eq_decide]
    constructor
    · intro h y hxy
      rw [← iha y]
      exact h (emb y) (by rw [hforth x y]; exact hxy)
    · intro h v hxv
      rcases hback x v hxv with ⟨y, rfl, hxy⟩
      rw [iha y]
      exact h y hxy

/-- Modal logic `S4` soundness, completeness, and explicit bounded `2 ^ |s4Subforms|`
preorder-Kripke finite-model property (`iff`). -/
theorem s4_kripke_fmp_completeness_iff (φ : S4Form) :
    S4Provable [] φ ↔
      ∀ (m : ℕ), 1 ≤ m → m ≤ 2 ^ φ.s4Subforms.card →
        ∀ (M : FinS4Kripke m) (w : Fin m), s4KripkeForces M w φ = true := by
  constructor
  · intro h m _ _ M w
    exact s4_kripke_soundness M h w (fun _ hm => (List.not_mem_nil hm).elim)
  · intro hsem
    by_contra hnot
    classical
    let S : Finset S4Form := φ.s4Subforms
    let IsS4ConsistentPartition : Finset S4Form → Prop := fun Δ =>
      ¬ S4Provable (Δ.toList ++ (S \ Δ).toList.map S4Form.s4Neg) .bot
    have hext : ∀ (A : Finset S4Form) (θ : S4Form), A ⊆ S → θ ∈ S →
        ¬ S4Provable A.toList θ →
        ∃ Δ : Finset S4Form, Δ ⊆ S ∧ A ⊆ Δ ∧ θ ∉ Δ ∧ IsS4ConsistentPartition Δ := fun A θ =>
      exists_signed_partition_avoiding S4Form.s4Neg S4Provable .bot
        (fun hm => .ax hm) (fun hsub h => s4_weaken hsub h)
        (fun {L γ} h1 h2 =>
          .mp ((s4_deduction_iff L γ.s4Neg .bot).mp h2) ((s4_deduction_iff L γ .bot).mp h1))
        (fun {L γ} h => .mp (.dne _ γ) ((s4_deduction_iff L γ.s4Neg .bot).mp h))
    let W : Finset (Finset S4Form) := S.powerset.filter IsS4ConsistentPartition
    have hnotEmpty : ¬ S4Provable (∅ : Finset S4Form).toList φ := by
      simpa only [Finset.toList_empty] using hnot
    rcases hext ∅ φ (Finset.empty_subset S) (mem_s4Subforms_self φ) hnotEmpty with
      ⟨Δ₀, hΔ₀S, _, hφnotΔ₀, hΔ₀cons⟩
    have hΔ₀W : Δ₀ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ₀S, hΔ₀cons⟩
    rcases card_filter_powerset_bounds S IsS4ConsistentPartition hΔ₀W with ⟨hm_pos, hm_le⟩
    let e : {Δ : Finset S4Form // Δ ∈ W} ≃ Fin W.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe W)
    let M : FinS4Kripke W.card :=
      { acc := fun i j =>
          decide (∀ α : S4Form, .box α ∈ (e.symm i).val → .box α ∈ (e.symm j).val)
        val := fun i q => decide (.var q ∈ (e.symm i).val)
        refl := fun _ => decide_eq_true (fun _ h => h)
        trans := fun _ _ _ hij hjk =>
          decide_eq_true (fun α h => (of_decide_eq_true hjk) α ((of_decide_eq_true hij) α h)) }
    have htruth : ∀ (η : S4Form), η ∈ S → ∀ (i : Fin W.card),
        s4KripkeForces M i η = true ↔ η ∈ (e.symm i).val := by
      intro η
      induction η with
      | var _ =>
        intro _ i
        simp only [s4KripkeForces, M, decide_eq_true_eq]
      | bot =>
        intro _ i
        have hcons := (Finset.mem_filter.mp (e.symm i).property).right
        constructor
        · intro h; cases h
        · intro h
          exact (hcons (.ax (List.mem_append_left _ (Finset.mem_toList.mpr h)))).elim
      | imp a b iha ihb =>
        intro hab i
        have hsub := s4Form_subforms_subset_of_mem hab
        have haS : a ∈ S := hsub (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (mem_s4Subforms_self a)))
        have hbS : b ∈ S := hsub (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (mem_s4Subforms_self b)))
        have hcons := (Finset.mem_filter.mp (e.symm i).property).right
        let ctx := (e.symm i).val.toList ++ (S \ (e.symm i).val).toList.map S4Form.s4Neg
        have hmem : ∀ {γ}, γ ∈ (e.symm i).val → S4Provable ctx γ := fun hγ =>
          .ax (List.mem_append_left _ (Finset.mem_toList.mpr hγ))
        have hneg : ∀ {γ}, γ ∈ S → γ ∉ (e.symm i).val → S4Provable ctx γ.s4Neg := fun hγS hγn =>
          .ax (List.mem_append_right _ (List.mem_map_of_mem
            (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hγS, hγn⟩))))
        have hcl : ∀ {γ}, γ ∈ S → S4Provable ctx γ → γ ∈ (e.symm i).val := by
          intro γ hγS hp
          by_contra hγn
          exact hcons (.mp (hneg hγS hγn) hp)
        simp only [s4KripkeForces, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          iha haS i, ihb hbS i]
        constructor
        · rintro (hna | hb)
          · apply hcl hab
            apply (s4_deduction_iff ctx a b).mp
            exact .mp (s4_exFalso _ b)
              (.mp (s4_weaken (fun _ hm => List.mem_cons_of_mem a hm) (hneg haS hna))
                (.ax List.mem_cons_self))
          · exact hcl hab (.mp (.axK ctx b a) (hmem hb))
        · intro h
          by_cases ha : a ∈ (e.symm i).val
          · exact Or.inr (hcl hbS (.mp (hmem h) (hmem ha)))
          · exact Or.inl ha
      | box a iha =>
        intro hbox i
        have hsub := s4Form_subforms_subset_of_mem hbox
        have haS : a ∈ S := hsub (Finset.mem_insert_of_mem (mem_s4Subforms_self a))
        have hΔiS : (e.symm i).val ⊆ S :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (e.symm i).property).left
        have hcons := (Finset.mem_filter.mp (e.symm i).property).right
        rw [s4KripkeForces, decide_eq_true_eq]
        constructor
        · intro hfor
          by_contra hnotbox
          let B : Finset S4Form :=
            (e.symm i).val.filter (fun γ => match γ with | .box _ => true | _ => false)
          have hBS : B ⊆ S := (Finset.filter_subset _ _).trans hΔiS
          have hBnot : ¬ S4Provable B.toList a := by
            intro hBa
            have hBbox : S4Provable (B.toList.map S4Form.box) (.box a) :=
              s4_box_list_imp B.toList a hBa
            have hBbox' : S4Provable B.toList (.box a) := by
              refine s4_cut (fun γ hγ => ?_) hBbox
              rcases List.mem_map.mp hγ with ⟨β, hβ, rfl⟩
              have hβB := Finset.mem_filter.mp (Finset.mem_toList.mp hβ)
              cases β with
              | var _ => cases hβB.right
              | bot => cases hβB.right
              | imp _ _ => cases hβB.right
              | box δ => exact .mp (.axFour _ δ) (.ax hβ)
            have hctxbox : S4Provable
                ((e.symm i).val.toList ++ (S \ (e.symm i).val).toList.map S4Form.s4Neg)
                (.box a) :=
              s4_weaken (fun γ hγ => List.mem_append_left _
                (Finset.mem_toList.mpr (Finset.filter_subset _ _ (Finset.mem_toList.mp hγ))))
                hBbox'
            have hnegbox : S4Provable
                ((e.symm i).val.toList ++ (S \ (e.symm i).val).toList.map S4Form.s4Neg)
                (S4Form.box a).s4Neg :=
              .ax (List.mem_append_right _ (List.mem_map_of_mem
                (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hbox, hnotbox⟩))))
            exact hcons (.mp hnegbox hctxbox)
          rcases hext B a hBS haS hBnot with ⟨Δ', hΔ'S, hBΔ', hanotΔ', hΔ'cons⟩
          have hΔ'W : Δ' ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΔ'S, hΔ'cons⟩
          let j : Fin W.card := e ⟨Δ', hΔ'W⟩
          have hacc : M.acc i j = true := by
            simp only [M, j, Equiv.symm_apply_apply, decide_eq_true_eq]
            intro α hα
            exact hBΔ' (Finset.mem_filter.mpr ⟨hα, rfl⟩)
          have hja := (iha haS j).mp (hfor j hacc)
          simp only [j, Equiv.symm_apply_apply] at hja
          exact hanotΔ' hja
        · intro hmem j hij
          have hboxj : .box a ∈ (e.symm j).val := (of_decide_eq_true hij) a hmem
          have hconsj := (Finset.mem_filter.mp (e.symm j).property).right
          rw [iha haS j]
          by_contra hanotj
          have hctxa : S4Provable
              ((e.symm j).val.toList ++ (S \ (e.symm j).val).toList.map S4Form.s4Neg) a :=
            .mp (.axT _ a) (.ax (List.mem_append_left _ (Finset.mem_toList.mpr hboxj)))
          have hnega : S4Provable
              ((e.symm j).val.toList ++ (S \ (e.symm j).val).toList.map S4Form.s4Neg)
              a.s4Neg :=
            .ax (List.mem_append_right _ (List.mem_map_of_mem
              (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨haS, hanotj⟩))))
          exact hconsj (.mp hnega hctxa)
    let i₀ : Fin W.card := e ⟨Δ₀, hΔ₀W⟩
    have htrue := hsem W.card hm_pos hm_le M i₀
    have hmem := (htruth φ (mem_s4Subforms_self φ) i₀).mp htrue
    simp only [i₀, Equiv.symm_apply_apply] at hmem
    exact hφnotΔ₀ hmem

private theorem exists_s4_countermodel_of_not_provable {χ : S4Form} (hnot : ¬ S4Provable [] χ) :
    ∃ (m : ℕ) (M : FinS4Kripke m) (w : Fin m), s4KripkeForces M w χ = false := by
  have hnotAll : ¬ ∀ (m : ℕ), 1 ≤ m → m ≤ 2 ^ χ.s4Subforms.card →
      ∀ (M : FinS4Kripke m) (w : Fin m), s4KripkeForces M w χ = true :=
    fun hall => hnot ((s4_kripke_fmp_completeness_iff χ).mpr hall)
  push Not at hnotAll
  rcases hnotAll with ⟨m, _, _, M, w, hne⟩
  exact ⟨m, M, w, Bool.eq_false_iff.mpr hne⟩

/-- Modal `S4` boxed disjunction property (`iff`): `⊢_S4 □φ ∨ □ψ` iff `⊢_S4 φ` or `⊢_S4 ψ`. -/
theorem s4_boxed_disjunction_property_iff (φ ψ : S4Form) :
    S4Provable [] (S4Form.s4Or (.box φ) (.box ψ)) ↔ S4Provable [] φ ∨ S4Provable [] ψ := by
  constructor
  · intro hor
    by_contra hnor
    push Not at hnor
    rcases exists_s4_countermodel_of_not_provable hnor.left with ⟨m₁, M₁, w₁, hφf⟩
    rcases exists_s4_countermodel_of_not_provable hnor.right with ⟨m₂, M₂, w₂, hψf⟩
    let G := glueS4KripkeRoot M₁ M₂
    let root : Fin (1 + m₁ + m₂) :=
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩
    have hsound := s4_kripke_soundness G hor root (fun _ hm => (List.not_mem_nil hm).elim)
    simp only [S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, Bool.or_false, Bool.not_not,
      Bool.or_eq_true, decide_eq_true_eq] at hsound
    rcases glueRaw_branch1 M₁.acc M₂.acc M₁.val M₂.val with ⟨hv1, hr1, hb1⟩
    rcases glueRaw_branch2 M₁.acc M₂.acc M₁.val M₂.val with ⟨hv2, hr2, hb2⟩
    have hroot_acc : ∀ w : Fin (1 + m₁ + m₂), G.acc root w = true := fun _ => by
      simp only [G, glueS4KripkeRoot, glueRawRel, root, ↓reduceDIte]
    rcases hsound with hboxφ | hboxψ
    · have h1 := hboxφ (glueEmb₁ w₁) (hroot_acc _)
      rw [s4KripkeForces_of_pMorphism M₁ G glueEmb₁ hv1 hr1 hb1 φ w₁, hφf] at h1
      cases h1
    · have h2 := hboxψ (glueEmb₂ w₂) (hroot_acc _)
      rw [s4KripkeForces_of_pMorphism M₂ G glueEmb₂ hv2 hr2 hb2 ψ w₂, hψf] at h2
      cases h2
  · rintro (hφ | hψ)
    · rw [S4Form.s4Or]
      apply (s4_deduction_iff [] (S4Form.box φ).s4Neg (S4Form.box ψ)).mp
      exact .mp (s4_exFalso _ (S4Form.box ψ)) (.mp (.ax List.mem_cons_self) (.nec _ hφ))
    · rw [S4Form.s4Or]
      exact .mp (.axK [] (S4Form.box ψ) (S4Form.box φ).s4Neg) (.nec [] hψ)

private def s4CountermodelS5B : FinS4Kripke 2 where
  acc := fun u v => decide (u.val ≤ v.val)
  val := fun u _ => decide (u.val = 0)
  refl := fun _ => decide_eq_true (Nat.le_refl _)
  trans := fun _ _ _ huv hvw =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true huv) (of_decide_eq_true hvw))

private theorem s4CountermodelS5B_boxdia0 (p : ℕ) :
    s4KripkeForces s4CountermodelS5B 0 (.box (S4Form.var p).s4Dia) = false := by
  have hM_dia1 : s4KripkeForces s4CountermodelS5B 1 (S4Form.var p).s4Dia = false := by
    rw [S4Form.s4Dia, S4Form.s4Neg, s4KripkeForces, s4KripkeForces, Bool.or_false,
      Bool.not_eq_false', s4KripkeForces, decide_eq_true_eq]
    intro v hv
    fin_cases v
    · simp only [s4CountermodelS5B, Fin.val_one] at hv
      cases hv
    · rfl
  rw [s4KripkeForces, decide_eq_false_iff_not]
  intro h
  have hc := h 1 (decide_eq_true (by simp only [Fin.val_zero, Fin.val_one]; omega))
  rw [hM_dia1] at hc
  cases hc

/-- Unprovability of the `S5` Euclidean axiom `◇p → □◇p` in `S4`. -/
theorem s4_not_provable_ax5 (p : ℕ) :
    ¬ S4Provable [] (.imp (S4Form.var p).s4Dia (.box (S4Form.var p).s4Dia)) := by
  intro hS5
  have hM_dia0 : s4KripkeForces s4CountermodelS5B 0 (S4Form.var p).s4Dia = true := by
    rw [S4Form.s4Dia, S4Form.s4Neg, s4KripkeForces, s4KripkeForces, Bool.or_false,
      Bool.not_eq_true', s4KripkeForces, decide_eq_false_iff_not]
    intro h
    have hc := h 0 (s4CountermodelS5B.refl 0)
    simp only [S4Form.s4Neg, s4KripkeForces, s4CountermodelS5B] at hc
    cases hc
  have hs := s4_kripke_soundness s4CountermodelS5B hS5 0 (fun _ hm => (List.not_mem_nil hm).elim)
  rw [s4KripkeForces, hM_dia0, s4CountermodelS5B_boxdia0 p] at hs
  cases hs

/-- Unprovability of the Brouwer symmetry axiom `p → □◇p` in `S4`. -/
theorem s4_not_provable_axB (p : ℕ) :
    ¬ S4Provable [] (.imp (.var p) (.box (S4Form.var p).s4Dia)) := by
  intro hB
  have hs := s4_kripke_soundness s4CountermodelS5B hB 0 (fun _ hm => (List.not_mem_nil hm).elim)
  rw [s4KripkeForces, s4CountermodelS5B_boxdia0 p] at hs
  cases hs

/-- Computable duplicate-free list of propositional variable indices occurring in an `S4Form`
(used by `s4DecideBool` for compressed valuation bitmasks). -/
@[expose] def S4Form.s4VarList : S4Form → List ℕ
  | .var p => [p]
  | .bot => []
  | .imp φ ψ => φ.s4VarList.foldr
      (fun x acc => if acc.contains x then acc else x :: acc) ψ.s4VarList
  | .box φ => φ.s4VarList

private theorem mem_s4VarList_of_mem_s4Subforms {φ : S4Form} {p : ℕ}
    (h : S4Form.var p ∈ φ.s4Subforms) : p ∈ φ.s4VarList := by
  induction φ with
  | var q =>
    simp only [S4Form.s4Subforms, Finset.mem_singleton, S4Form.var.injEq] at h
    subst h; exact List.mem_singleton_self _
  | bot =>
    simp only [S4Form.s4Subforms, Finset.mem_singleton, reduceCtorEq] at h
  | imp a b iha ihb =>
    simp only [S4Form.s4Subforms, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at h
    simp only [S4Form.s4VarList, mem_foldr_insertUnique]
    exact h.imp iha ihb
  | box a iha =>
    simp only [S4Form.s4Subforms, Finset.mem_insert, reduceCtorEq, false_or] at h
    exact iha h

/-- Computable Boolean decision function for `S4Provable [] φ` via exhaustive preorder-Kripke
model checking up to `2 ^ φ.s4Subforms.card` worlds, with valuations compressed to
`Fin φ.s4VarList.length` distinct variables.

Note on complexity: this brute-force finite-model-property procedure enumerates up to
`2 ^ (n² + n · |φ.s4VarList|)` bitmasks per world count `n ≤ 2 ^ |s4Subforms φ|` (worst-case
`O(2 ^ (4 ^ |s4Subforms φ|))`), intended for decidability proofs and tiny formulas rather than
kernel evaluation on large formulas. -/
@[expose] def s4DecideBool (φ : S4Form) : Bool :=
  let vars := φ.s4VarList
  let k := vars.length
  decide (∀ m : Fin (2 ^ φ.s4Subforms.card),
    let n := m.val + 1
    ∀ relMask : Fin (2 ^ (n * n)),
      let acc : Fin n → Fin n → Bool := fun u v => relMask.val.testBit (u.val * n + v.val)
      ∀ (hrefl : ∀ w : Fin n, acc w w = true)
        (htrans : ∀ u v w : Fin n, acc u v = true → acc v w = true → acc u w = true),
      ∀ valMask : Fin (2 ^ (n * k)),
        let val : Fin n → ℕ → Bool := fun u p =>
          match vars.findIdx? (· == p) with
          | some j => valMask.val.testBit (u.val * k + j)
          | none => false
        ∀ w : Fin n,
          s4KripkeForces ⟨acc, val, hrefl, htrans⟩ w φ = true)

private theorem s4KripkeForces_congr_val {m : ℕ} (M₁ M₂ : FinS4Kripke m)
    (hacc : M₁.acc = M₂.acc) (φ : S4Form)
    (hval : ∀ (u : Fin m) (p : ℕ), S4Form.var p ∈ φ.s4Subforms → M₁.val u p = M₂.val u p)
    (w : Fin m) : s4KripkeForces M₁ w φ = s4KripkeForces M₂ w φ := by
  induction φ generalizing w with
  | var p => exact hval w p (Finset.mem_singleton_self _)
  | bot => rfl
  | imp a b iha ihb =>
    simp only [s4KripkeForces]
    rw [iha (fun u p hp => hval u p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))) w,
      ihb (fun u p hp => hval u p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))) w]
  | box a iha =>
    rw [s4KripkeForces, s4KripkeForces, decide_eq_decide]
    refine forall_congr' fun v => ?_
    rw [hacc, iha (fun u p hp => hval u p (Finset.mem_insert_of_mem hp)) v]

/-- Exact soundness and completeness of the computable modal `S4` decision procedure
`s4DecideBool`. -/
theorem s4DecideBool_eq_true_iff (φ : S4Form) :
    s4DecideBool φ = true ↔ S4Provable [] φ := by
  rw [s4_kripke_fmp_completeness_iff φ, s4DecideBool, decide_eq_true_eq]
  let vars := φ.s4VarList
  constructor
  · intro h m hm1 hm2 M w
    cases m with
    | zero => omega
    | succ r =>
      rcases exists_preorder_masks M.acc M.val vars M.refl M.trans with
        ⟨relMask, valMask, haccFun, hrefl, htrans, _, hvalEq⟩
      rw [← h ⟨r, by omega⟩ relMask hrefl htrans valMask w]
      exact (s4KripkeForces_congr_val _ M haccFun φ
        (fun u p hp => hvalEq u p (mem_s4VarList_of_mem_s4Subforms hp)) w).symm
  · intro h m
    dsimp only
    intro relMask hrefl htrans valMask w
    exact h (m.val + 1) (Nat.succ_pos m.val) (Nat.succ_le_of_lt m.isLt) _ w

/-- Computable `Decidable` instance for modal `S4` theoremhood `S4Provable [] φ` backed by
`s4DecideBool` (worst-case doubly exponential in `|s4Subforms φ|`; intended for decidability
proofs and tiny formulas). -/
instance instDecidableS4ProvableNil (φ : S4Form) : Decidable (S4Provable [] φ) :=
  decidable_of_iff (s4DecideBool φ = true) (s4DecideBool_eq_true_iff φ)

/-- K. Gödel (1933) and J. C. C. McKinsey and A. Tarski's (1948, exact locators not verified
offline) modal box translation `Proposition ℕ → S4Form`. -/
@[expose] def godelBoxTrans : Proposition ℕ → S4Form
  | .atom p => .box (.var p)
  | .falsum => .bot
  | .and φ ψ => S4Form.s4And (godelBoxTrans φ) (godelBoxTrans ψ)
  | .or φ ψ => S4Form.s4Or (godelBoxTrans φ) (godelBoxTrans ψ)
  | .imp φ ψ => .box (.imp (godelBoxTrans φ) (godelBoxTrans ψ))

private theorem s4_forces_godelBoxTrans_monotone {m : ℕ} (M : FinS4Kripke m) (φ : Proposition ℕ)
    {u v : Fin m} (huv : M.acc u v = true)
    (hu : s4KripkeForces M u (godelBoxTrans φ) = true) :
    s4KripkeForces M v (godelBoxTrans φ) = true := by
  induction φ generalizing u v with
  | atom _ =>
    rw [godelBoxTrans, s4KripkeForces, decide_eq_true_eq] at hu ⊢
    exact fun w hvw => hu w (M.trans u v w huv hvw)
  | falsum => cases hu
  | and _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4And, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
      Bool.not_or, Bool.not_not, Bool.and_eq_true] at hu ⊢
    exact ⟨iha huv hu.left, ihb huv hu.right⟩
  | or _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
      Bool.not_not, Bool.or_eq_true] at hu ⊢
    exact hu.elim (fun ha => Or.inl (iha huv ha)) (fun hb => Or.inr (ihb huv hb))
  | imp _ _ _ _ =>
    rw [godelBoxTrans, s4KripkeForces, decide_eq_true_eq] at hu ⊢
    exact fun w hvw => hu w (M.trans u v w huv hvw)

private theorem s4_forces_godelBoxTrans_eq_ipc {m : ℕ} (M : FinPosetKripke m) (w : Fin m)
    (φ : Proposition ℕ) :
    s4KripkeForces ⟨M.leRel, M.val, M.refl, M.trans⟩ w (godelBoxTrans φ) =
      ipcKripkeForces M w φ := by
  induction φ generalizing w with
  | atom p =>
    rw [godelBoxTrans, s4KripkeForces, ipcKripkeForces]
    cases hval : M.val w p
    · rw [decide_eq_false_iff_not]
      intro h
      have hc := h w (M.refl w)
      simp only [s4KripkeForces, hval] at hc
      cases hc
    · rw [decide_eq_true_eq]
      exact fun v hwv => M.monotone_val w v p hwv hval
  | falsum => rfl
  | and _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4And, S4Form.s4Neg, s4KripkeForces, ipcKripkeForces,
      Bool.or_false, Bool.not_or, Bool.not_not, iha w, ihb w]
  | or _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, ipcKripkeForces,
      Bool.or_false, Bool.not_not, iha w, ihb w]
  | imp _ _ iha ihb =>
    rw [godelBoxTrans, s4KripkeForces, ipcKripkeForces, decide_eq_decide]
    refine forall_congr' fun v => imp_congr_right fun _ => ?_
    rw [s4KripkeForces, iha v, ihb v]
    cases ipcKripkeForces M v _ <;> cases ipcKripkeForces M v _ <;> decide

/-- Box stability of the Gödel–McKinsey–Tarski translation: `⊢_S4 T(φ) → □T(φ)`. -/
theorem godelBoxTrans_box_stable (φ : Proposition ℕ) :
    S4Provable [] (.imp (godelBoxTrans φ) (.box (godelBoxTrans φ))) := by
  refine (s4_kripke_fmp_completeness_iff _).mpr (fun m _ _ M w => ?_)
  rw [s4KripkeForces, Bool.or_eq_true, s4KripkeForces, decide_eq_true_eq]
  by_cases hw : s4KripkeForces M w (godelBoxTrans φ) = true
  · exact Or.inr (fun v hwv => s4_forces_godelBoxTrans_monotone M φ hwv hw)
  · left
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact hw

/-- K. Gödel (1933) and J. C. C. McKinsey and A. Tarski's (1948, exact locators not verified
offline) faithful `IPC ↪ S4` embedding (`iff`). -/
theorem godel_mckinsey_tarski_s4_embedding_iff (φ : Proposition ℕ) :
    IPCProvable [] φ ↔ S4Provable [] (godelBoxTrans φ) := by
  constructor
  · intro hipc
    refine (s4_kripke_fmp_completeness_iff (godelBoxTrans φ)).mpr (fun m _ _ M w => ?_)
    let _ : HeytingAlgebra (PreorderUpset M.acc) := preorderUpsetHeyting M.acc M.refl M.trans
    let up : ℕ → PreorderUpset M.acc := fun p =>
      ⟨Finset.univ.filter (fun u => s4KripkeForces M u (.box (.var p)) = true),
        fun u hu v huv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          s4_forces_godelBoxTrans_monotone M (.atom p) huv (Finset.mem_filter.mp hu).right⟩⟩
    have heval : ∀ (ψ : Proposition ℕ) (u : Fin m),
        u ∈ (Proposition.eval up ψ).carrier ↔ s4KripkeForces M u (godelBoxTrans ψ) = true := by
      intro ψ
      induction ψ with
      | atom _ =>
        intro u
        simp only [Proposition.eval, up, godelBoxTrans, Finset.mem_filter, Finset.mem_univ,
          true_and]
      | falsum =>
        intro u
        change u ∈ (∅ : Finset (Fin m)) ↔ false = true
        simp only [Finset.notMem_empty, Bool.false_eq_true]
      | and a b iha ihb =>
        intro u
        change u ∈ (Proposition.eval up a).carrier ∩ (Proposition.eval up b).carrier ↔ _
        simp only [godelBoxTrans, S4Form.s4And, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
          Bool.not_or, Bool.not_not, Bool.and_eq_true, Finset.mem_inter, iha u, ihb u]
      | or a b iha ihb =>
        intro u
        change u ∈ (Proposition.eval up a).carrier ∪ (Proposition.eval up b).carrier ↔ _
        simp only [godelBoxTrans, S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
          Bool.not_not, Bool.or_eq_true, Finset.mem_union, iha u, ihb u]
      | imp a b iha ihb =>
        intro u
        rw [godelBoxTrans, s4KripkeForces, decide_eq_true_eq]
        change u ∈ Finset.univ.filter (fun x => ∀ y : Fin m, M.acc x y = true →
            y ∈ (Proposition.eval up a).carrier → y ∈ (Proposition.eval up b).carrier) ↔ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iha, ihb]
        refine forall_congr' fun v => imp_congr_right fun _ => ?_
        rw [s4KripkeForces]
        cases s4KripkeForces M v (godelBoxTrans a) <;>
          cases s4KripkeForces M v (godelBoxTrans b) <;> decide
    have htop : Proposition.eval up φ = ⊤ :=
      ipc_heyting_soundness hipc up (fun _ hm => (List.not_mem_nil hm).elim)
    have hwMem : w ∈ (Proposition.eval up φ).carrier := by
      rw [htop]; exact Finset.mem_univ w
    exact (heval φ w).mp hwMem
  · intro hs4
    refine (ipc_kripke_fmp_completeness_iff φ).mpr (fun m _ _ M w => ?_)
    let M' : FinS4Kripke m := ⟨M.leRel, M.val, M.refl, M.trans⟩
    have hs := s4_kripke_soundness M' hs4 w (fun _ hm => (List.not_mem_nil hm).elim)
    rw [s4_forces_godelBoxTrans_eq_ipc M w φ] at hs
    exact hs

end Cslib.Logic.IntuitionisticHeytingAndKripke
