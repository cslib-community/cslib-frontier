/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.ProofSystem.Optimal
public import CslibFrontier.Computability.Complexity.ProofSystem.Resolution
public import CslibFrontier.Logics.Propositional.CNF.Compact
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.ExtendedFrege.CookReckhow
public import CslibFrontier.Logics.Propositional.Frege.ListConnectives
public import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propositional Reflection Principles, Reflection-Implies-Simulation, and `EF` Proofs of `RFN(Res)`

This module formalizes **propositional reflection principles** `RFN(P)` and **consistency
principles** `CON(P)` for arbitrary Cook–Reckhow propositional proof systems
`P : Cslib.Complexity.ProofSystem encCNF UNSAT`, proving the Cook / Krajíček–Pudlák
**reflection-implies-simulation theorem** for Extended Frege (`EF`) and constructing explicit
polynomial-symbol-size `EF` proofs of `RFN(Resolution)` ([Cook1975]; [CookReckhow1979];
[KrajicekPudlak1989]; [Krajicek1995]; [Krajicek2019]):

1. **Constant substitution, atom compaction, and circuit-trace evaluation in `EF` (Part 1):**
   - `EF.IsProof.mapAtoms`: injective atom relabelling preserves `EF.IsProof` and exact
     `Frege.proofSize`.
   - `EF.IsProof.subst_const`: partial substitution of Boolean constants (`Frege.Formula.boolConst`)
     for any subset of the target variables of a closed `EF` derivation (`Γ = []`) preserves
     `EF.IsProof` with linear symbol-size blowup `≤ 3 * Frege.proofSize L`.
   - `EF.RefutableInSize.of_compact`: transfers any `EF` refutation of `φ.compact` back to `φ`
     with identical symbol size.
   - `EF.exists_frege_andList_subst_circuitExtLines`: any concrete-input substitution of
     `EF.circuitExtLines w c.program` (setting every wire to its exact Boolean trace value) has a
     closed polynomial-size `Frege` proof of its conjunction.
2. **Propositional reflection principles `rfnFormula` and Reflection-Implies-Simulation (Part 2):**
   - Encodes a CNF with `m` clauses over `n` variables as a `2 * m * n`-bit signed-literal matrix
     (`cnfMatrixBits`, `matrixBitsToCNF`), paired with `cnfSatFormula n m L` asserting that a truth
     assignment `α : Fin n → Bool` satisfies every clause.
   - `exists_verifierCircuitFamily_of_proofSystem`: unconditionally extracts a polynomial-size
     sound De Morgan verifier circuit family `VerifierCircuitFamily P` for **every** Cook–Reckhow
     proof system `P : ProofSystem encCNF UNSAT` via `CNF.computableInPolyTime_compact`,
     `Cslib.Circuits.Boolean.PPoly.exists_of_polyTime`, and
     `Cslib.Circuits.Boolean.complexity_substitute_le`.
   - `rfnFormula V`: the propositional reflection tautology
     `andList (EF.circuitExtLines w V.program) → var (w (V.outputs 0)) → cnfSatFormula n m L → ⊥`
     (`eval_rfnFormula_eq_true`).
   - `EF.refutableInSize_of_derivableInSize_rfnFormula` &
     `EF.proofSystem_simulates_of_hasPolyReflection`: non-uniform reflection-implies-simulation
     theorem (`EF.proofSystem.Simulates P`) from polynomial-size `EF` proofs of `rfnFormula` for a
     sound `VerifierCircuitFamily P` ([Cook1975]; [KrajicekPudlak1989]).
   - `EF.proofSystem_isOptimal_of_forall_hasPolyReflection` &
     `exists_proofSystem_not_hasPolyReflection_of_not_exists_isOptimal`: optimality bridge for `EF`.
3. **Propositional consistency `conFormula` and `RFN → CON` (Part 3):**
   - `conFormula V` (`m = 0`, asserting `V` rejects every purported proof of the trivially
     satisfiable empty CNF `[]`) and linear-size `EF` reduction
     `EF.derivableInSize_conFormula_of_rfnFormula`.
4. **Explicit polynomial-symbol-size `EF` proofs of `RFN(Resolution)`, concrete
   `HasPolyReflection` instance, and simulation of Resolution (Part 4):**
   - `rfnResolution n m s hs`: explicit propositional reflection tautology for `s`-line Resolution
     refutations of `m`-clause CNFs over `n` variables (`eval_rfnResolution_eq_true`).
   - `EF.derivableInSize_rfnResolution`: explicit polynomial-symbol-size `EF` proof of
     `rfnResolution n m s hs` using `2 + s` fresh extension atoms to keep every inductive line
     truth invariant of constant formula size.
   - `EF.resVerifierCircuit`, `EF.resVerifierCircuitFamily`, and
     `EF.hasPolyReflection_resVerifierCircuitFamily`: compiles `resProofValidFormula` into a De
     Morgan verifier circuit family for `Resolution.proofSystem` and proves
     `HasPolyReflection resVerifierCircuitFamily` via `derivableInSize_rfnResolution`.
   - `EF.proofSystem_simulates_resolution`: derives `EF.proofSystem.Simulates
     Resolution.proofSystem` directly from `proofSystem_simulates_of_hasPolyReflection` applied to
     `resVerifierCircuitFamily` and `hasPolyReflection_resVerifierCircuitFamily`.

## Scope and citation note

This module proves the non-uniform reflection-implies-simulation direction (`HasPolyReflection V` ⇒
`EF.proofSystem.Simulates P`) for arbitrary `P : ProofSystem encCNF UNSAT`, `RFN → CON`, and an
explicit checked instance `resVerifierCircuitFamily : VerifierCircuitFamily Resolution.proofSystem`
satisfying `HasPolyReflection resVerifierCircuitFamily` (yielding `EF.proofSystem.Simulates
Resolution.proofSystem` through the general theorem). The converse direction (`EF.Simulates P` ⇒
polynomial-size `EF` proofs of `RFN(P)`), uniform `PSimulates` via `PV`-provable soundness, and
explicit `RFN(CP*)` / `RFN(Frege)` instances are left to future work. Paper citations
([Cook1975]; [CookReckhow1979]; [KrajicekPudlak1989]; [Krajicek1995]; [Krajicek2019]) identify
the classical sources of these results; specific theorem-level locators in those texts were not
directly consulted.

## Main definitions

* `Cslib.Logic.PL.EF.RFNVar`, `Cslib.Logic.PL.EF.cnfMatrixBits`,
  `Cslib.Logic.PL.EF.matrixBitsToCNF`, `Cslib.Logic.PL.EF.cnfSatFormula`: canonical bit-matrix
  CNF representation and propositional satisfiability formula.
* `Cslib.Logic.PL.EF.IsSoundVerifierCircuit`, `Cslib.Logic.PL.EF.VerifierCircuitFamily`,
  `Cslib.Logic.PL.EF.rfnFormula`, `Cslib.Logic.PL.EF.HasPolyReflection`,
  `Cslib.Logic.PL.EF.conFormula`: propositional reflection and consistency principles.
* `Cslib.Logic.PL.EF.ResRFNVar`, `Cslib.Logic.PL.EF.resProofValidFormula`,
  `Cslib.Logic.PL.EF.rfnResolution`, `Cslib.Logic.PL.EF.resVerifierCircuit`,
  `Cslib.Logic.PL.EF.resVerifierCircuitFamily`: explicit propositional reflection principle and
  compiled De Morgan verifier circuit family for Resolution.

## Main results

* `Cslib.Logic.PL.EF.IsProof.mapAtoms`, `Cslib.Logic.PL.EF.IsProof.subst_const`,
  `Cslib.Logic.PL.EF.RefutableInSize.of_compact`: injective relabelling, linear-size constant
  substitution, and compaction transfer for Extended Frege.
* `Cslib.Logic.PL.EF.exists_verifierCircuitFamily_of_proofSystem`: unconditional extraction of a
  polynomial-size sound verifier circuit family for every `P : ProofSystem encCNF UNSAT`.
* `Cslib.Logic.PL.EF.eval_rfnFormula_eq_true`,
  `Cslib.Logic.PL.EF.refutableInSize_of_derivableInSize_rfnFormula`,
  `Cslib.Logic.PL.EF.proofSystem_simulates_of_hasPolyReflection`: non-uniform Cook /
  Krajíček–Pudlák reflection-implies-simulation theorem for `EF`.
* `Cslib.Logic.PL.EF.proofSystem_isOptimal_of_forall_hasPolyReflection`,
  `Cslib.Complexity.ProofSystem.exists_proofSystem_not_hasPolyReflection_of_not_exists_isOptimal`:
  optimality consequences for `EF`.
* `Cslib.Logic.PL.EF.derivableInSize_conFormula_of_rfnFormula`: linear-size `EF` reduction from
  `RFN` to `CON`.
* `Cslib.Logic.PL.EF.eval_rfnResolution_eq_true`, `Cslib.Logic.PL.EF.derivableInSize_rfnResolution`,
  `Cslib.Logic.PL.EF.hasPolyReflection_resVerifierCircuitFamily`,
  `Cslib.Logic.PL.EF.proofSystem_simulates_resolution`: explicit polynomial-size `EF` proofs of
  `RFN(Resolution)`, concrete `HasPolyReflection` witness for `resVerifierCircuitFamily`, and
  reflection-based Cook–Reckhow simulation of `Resolution.proofSystem`.

## References

* [S. A. Cook, *Feasibly constructive proofs and the propositional calculus*][Cook1975]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*][Krajicek1995]
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019]
* [J. Krajíček, P. Pudlák, *Propositional proof systems, the consistency of first order theories
  and the complexity of computations*][KrajicekPudlak1989]
-/

public section

namespace Cslib.Logic.PL

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Frege Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Constant Substitution, Atom Relabelling, and `Frege`/`EF` Schema Toolkit -/

namespace EF

private theorem eval_boolConst {V : Type*} (σ : V → Bool) (b : Bool) :
    (boolConst b : Formula V).eval σ = b := by
  cases b <;> rfl

private theorem mem_atoms_iff {V : Type*} {A B : Formula V} {v : V} :
    v ∈ (Formula.iff A B).atoms ↔ v ∈ A.atoms ∨ v ∈ B.atoms := by
  simp only [Formula.iff, Proposition.atoms, List.mem_append]
  tauto

private theorem subst_iff {α β : Type*} (f : α → Formula β) (A B : Formula α) :
    (Formula.iff A B).subst f = Formula.iff (A.subst f) (B.subst f) := rfl

private theorem subst_boolConst {α β : Type*} (f : α → Formula β) (b : Bool) :
    (boolConst b : Formula α).subst f = boolConst b := by
  cases b <;> rfl

private theorem isAxiom_subst {α β : Type*} (f : α → Formula β) {ψ : Formula α}
    (h : Frege.IsAxiom ψ) : Frege.IsAxiom (ψ.subst f) := by
  cases h with
  | k A B => exact .k (A.subst f) (B.subst f)
  | s A B C => exact .s (A.subst f) (B.subst f) (C.subst f)
  | dne A => exact .dne (A.subst f)
  | andElimL A B => exact .andElimL (A.subst f) (B.subst f)
  | andElimR A B => exact .andElimR (A.subst f) (B.subst f)
  | andIntro A B => exact .andIntro (A.subst f) (B.subst f)
  | orIntroL A B => exact .orIntroL (A.subst f) (B.subst f)
  | orIntroR A B => exact .orIntroR (A.subst f) (B.subst f)
  | orElim A B C => exact .orElim (A.subst f) (B.subst f) (C.subst f)

private theorem frege_isProof_subst {α β : Type*} (f : α → Formula β)
    {Γ L : List (Formula α)} (h : Frege.IsProof Γ L) :
    Frege.IsProof (Γ.map (Proposition.subst f)) (L.map (Proposition.subst f)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hψ ih => exact ih.hyp (List.mem_map_of_mem hψ)
  | ax _ hax ih => exact ih.ax (isAxiom_subst f hax)
  | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)

private theorem size_subst_le {α β : Type*} {f : α → Formula β} {M : ℕ}
    (hM : ∀ a, (f a).size ≤ M) (φ : Formula α) :
    (φ.subst f).size ≤ φ.size * max 1 M := by
  induction φ with
  | atom a =>
    have := hM a
    simp only [Proposition.subst, Proposition.size, one_mul]
    omega
  | falsum =>
    simp only [Proposition.subst, Proposition.size, one_mul]
    omega
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    change (A.subst f).size + (B.subst f).size + 1 ≤ (A.size + B.size + 1) * max 1 M
    have h1 : 1 ≤ max 1 M := le_max_left 1 M
    nlinarith

private theorem proofSize_map_subst_le {α β : Type*} {f : α → Formula β} {M : ℕ}
    (hM : ∀ a, (f a).size ≤ M) (L : List (Formula α)) :
    proofSize (L.map (Proposition.subst f)) ≤ proofSize L * max 1 M := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    have hφ := size_subst_le hM φ
    simp only [List.map_cons, proofSize_cons, add_mul]
    omega

/-! #### Atom occurrences under substitution and injective atom relabelling -/

private theorem mem_atoms_subst_iff {α β : Type*} (f : α → Formula β) (φ : Formula α) (v : β) :
    v ∈ (φ.subst f).atoms ↔ ∃ a ∈ φ.atoms, v ∈ (f a).atoms := by
  induction φ with
  | atom a => simp [Proposition.subst, Proposition.atoms]
  | falsum => simp [Proposition.subst, Proposition.atoms]
  | and A B ihA ihB =>
    change v ∈ (Proposition.and (A.subst f) (B.subst f)).atoms ↔ _
    simp only [Proposition.atoms, List.mem_append, ihA, ihB]
    exact ⟨by rintro (⟨a, ha, hv⟩ | ⟨a, ha, hv⟩) <;> exact ⟨a, by tauto, hv⟩,
      fun ⟨a, hab, hv⟩ => hab.elim (fun ha => Or.inl ⟨a, ha, hv⟩) (fun hb => Or.inr ⟨a, hb, hv⟩)⟩
  | or A B ihA ihB =>
    change v ∈ (Proposition.or (A.subst f) (B.subst f)).atoms ↔ _
    simp only [Proposition.atoms, List.mem_append, ihA, ihB]
    exact ⟨by rintro (⟨a, ha, hv⟩ | ⟨a, ha, hv⟩) <;> exact ⟨a, by tauto, hv⟩,
      fun ⟨a, hab, hv⟩ => hab.elim (fun ha => Or.inl ⟨a, ha, hv⟩) (fun hb => Or.inr ⟨a, hb, hv⟩)⟩
  | imp A B ihA ihB =>
    change v ∈ (Proposition.imp (A.subst f) (B.subst f)).atoms ↔ _
    simp only [Proposition.atoms, List.mem_append, ihA, ihB]
    exact ⟨by rintro (⟨a, ha, hv⟩ | ⟨a, ha, hv⟩) <;> exact ⟨a, by tauto, hv⟩,
      fun ⟨a, hab, hv⟩ => hab.elim (fun ha => Or.inl ⟨a, ha, hv⟩) (fun hb => Or.inr ⟨a, hb, hv⟩)⟩

private theorem eval_subst_bool {α β : Type*} (f : α → Formula β) (τ : β → Bool) (φ : Formula α) :
    (φ.subst f).eval τ = φ.eval (fun a => (f a).eval τ) := by
  induction φ with
  | atom a => rfl
  | falsum => rfl
  | and A B ihA ihB =>
    change (Proposition.and (A.subst f) (B.subst f)).eval τ = _
    rw [Proposition.eval_and_bool, Proposition.eval_and_bool, ihA, ihB]
  | or A B ihA ihB =>
    change (Proposition.or (A.subst f) (B.subst f)).eval τ = _
    rw [Proposition.eval_or_bool, Proposition.eval_or_bool, ihA, ihB]
  | imp A B ihA ihB =>
    change (Proposition.imp (A.subst f) (B.subst f)).eval τ = _
    rw [Proposition.eval_imp_bool, Proposition.eval_imp_bool, ihA, ihB]

private theorem atoms_boolConst {V : Type*} (b : Bool) : (boolConst b : Formula V).atoms = [] := by
  cases b <;> simp [boolConst, Top.top, Proposition.verum, Proposition.atoms]

private theorem mem_atoms_subst_var_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (ψ : Formula α) (v : α)
    (hv : f v ∈ (ψ.subst (var ∘ f)).atoms) : v ∈ ψ.atoms := by
  rw [mem_atoms_subst_iff] at hv
  obtain ⟨a, ha, hva⟩ := hv
  simp only [Function.comp_apply, Proposition.atoms, List.mem_singleton] at hva
  exact hf hva ▸ ha

/-- **Injective atom relabelling for Extended Frege**: mapping an injective `f : α → β` across an
`EF` proof preserves validity and exact symbol size. -/
theorem IsProof.mapAtoms {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {Γ L : List (Formula α)} {φ : Formula α} (h : IsProof Γ φ L) :
    IsProof (Γ.map (Proposition.subst (var ∘ f))) (φ.subst (var ∘ f))
      (L.map (Proposition.subst (var ∘ f))) := by
  induction h with
  | nil => exact .nil
  | hyp _ hψ ih => exact ih.hyp (List.mem_map_of_mem hψ)
  | ax _ hax ih => exact ih.ax (isAxiom_subst _ hax)
  | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
  | @ext L₀ v ψ _ hvψ hvΓ hvφ hvL ih =>
    simp only [List.map_cons, subst_iff]
    refine ih.ext (fun h => hvψ (mem_atoms_subst_var_of_injective hf ψ v h)) ?_
      (fun h => hvφ (mem_atoms_subst_var_of_injective hf φ v h)) ?_
    · intro γ' hγ' h
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hγ'
      exact hvΓ γ hγ (mem_atoms_subst_var_of_injective hf γ v h)
    · intro χ' hχ' h
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
      exact hvL χ hχ (mem_atoms_subst_var_of_injective hf χ v h)

/-- Injective atom relabelling preserves `Frege.proofSize` verbatim. -/
theorem proofSize_map_var {α β : Type*} (f : α → β) (L : List (Formula α)) :
    proofSize (L.map (Proposition.subst (var ∘ f))) = proofSize L := by
  have hsize : ∀ φ : Formula α, (φ.subst (var ∘ f)).size = φ.size := by
    intro φ
    induction φ with
    | atom _ => rfl
    | falsum => rfl
    | and A B ihA ihB =>
      change (Proposition.and (A.subst (var ∘ f)) (B.subst (var ∘ f))).size = _
      simp only [Proposition.size, ihA, ihB]
    | or A B ihA ihB =>
      change (Proposition.or (A.subst (var ∘ f)) (B.subst (var ∘ f))).size = _
      simp only [Proposition.size, ihA, ihB]
    | imp A B ihA ihB =>
      change (Proposition.imp (A.subst (var ∘ f)) (B.subst (var ∘ f))).size = _
      simp only [Proposition.size, ihA, ihB]
  induction L with
  | nil => rfl
  | cons φ L ih => simp [proofSize_cons, hsize, ih]

/-- **Linear-size partial constant substitution for closed `EF` proofs**: in any `EF` proof of a
target formula `φ` from no hypotheses (`Γ = []`), substituting Boolean constants (`boolConst`) on
any subset `S` of the target variables `φ.atoms` (leaving all other atoms unchanged) yields a valid
`EF` proof of `φ.subst σ` of symbol size at most `3 * proofSize L`. -/
theorem IsProof.subst_const {V : Type*} {φ : Formula V} {L : List (Formula V)}
    (h : IsProof [] φ L) (σ : V → Formula V)
    (hconst : ∀ v, σ v = var v ∨ (v ∈ φ.atoms ∧ ∃ b : Bool, σ v = boolConst b)) :
    IsProof [] (φ.subst σ) (L.map (Proposition.subst σ)) ∧
      proofSize (L.map (Proposition.subst σ)) ≤ 3 * proofSize L := by
  have hfix : ∀ v, v ∉ φ.atoms → σ v = var v := fun v hv => by
    rcases hconst v with h1 | ⟨hmem, -⟩
    · exact h1
    · exact absurd hmem hv
  have hnotmem : ∀ (ψ : Formula V) (v : V), v ∉ φ.atoms → v ∉ ψ.atoms →
      v ∉ (ψ.subst σ).atoms := by
    intro ψ v hvφ hvψ hmem
    rw [mem_atoms_subst_iff] at hmem
    obtain ⟨a, ha, hva⟩ := hmem
    rcases hconst a with hvar | ⟨-, b, hb⟩
    · rw [hvar, Proposition.atoms, List.mem_singleton] at hva
      exact hvψ (hva ▸ ha)
    · rw [hb, atoms_boolConst] at hva
      cases hva
  have hproof : IsProof [] (φ.subst σ) (L.map (Proposition.subst σ)) := by
    induction h with
    | nil => exact .nil
    | hyp _ hψ _ => cases hψ
    | ax _ hax ih => exact ih.ax (isAxiom_subst σ hax)
    | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
    | @ext L₀ v ψ _ hvψ _ hvφ hvL ih =>
      simp only [List.map_cons, subst_iff]
      have hσv : (var v).subst σ = var v := hfix v hvφ
      rw [hσv]
      refine ih.ext (hnotmem ψ v hvφ hvψ) (by simp) (hnotmem φ v hvφ hvφ) ?_
      intro χ' hχ'
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
      exact hnotmem χ v hvφ (hvL χ hχ)
  have hM : ∀ v, (σ v).size ≤ 3 := fun v => by
    rcases hconst v with hvar | ⟨-, b, hb⟩
    · rw [hvar]; simp [Proposition.size]
    · rw [hb]; exact size_boolConst_le b
  have hsize : proofSize (L.map (Proposition.subst σ)) ≤ 3 * proofSize L := by
    have h1 := proofSize_map_subst_le hM L
    have hmax : max 1 3 = 3 := rfl
    rw [hmax, mul_comm] at h1
    exact h1
  exact ⟨hproof, hsize⟩

/-- **Compaction transfer for `EF` refutations**: any `EF` refutation of `φ.compact` transfers back
to an `EF` refutation of `φ` with the exact same symbol size. -/
theorem RefutableInSize.of_compact {φ : CNF ℕ} {s : ℕ}
    (h : RefutableInSize (φ.compact.map Clause.toFormula) s) :
    RefutableInSize (φ.map Clause.toFormula) s := by
  classical
  let B : ℕ := φ.vars.foldr max 0 + 1
  have hltB : ∀ v ∈ φ.vars, v < B := by
    intro v hv
    have hle : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
      intro l x hx
      induction l with
      | nil => cases hx
      | cons a l ih =>
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact le_max_left _ _
        · exact (ih hx').trans (le_max_right _ _)
    have := hle φ.vars v hv
    dsimp only [B]; omega
  let uncomp : ℕ → ℕ := fun i =>
    if hi : i ∈ φ.compact.vars then φ.vars[i]'(CNF.mem_vars_compact_lt φ hi) else i + B
  have huncomp_idxOf : ∀ v ∈ φ.vars, uncomp (φ.vars.idxOf v) = v := by
    intro v hv
    have hmem_c : φ.vars.idxOf v ∈ φ.compact.vars := by
      simp only [CNF.compact, CNF.vars, CNF.relabel, List.mem_map, List.mem_flatten] at hv ⊢
      obtain ⟨l, ⟨c, hc, hl⟩, rfl⟩ := hv
      exact ⟨(φ.vars.idxOf l.1, l.2), ⟨Clause.relabel φ.vars.idxOf c,
        ⟨c, hc, rfl⟩, List.mem_map.2 ⟨l, hl, rfl⟩⟩, rfl⟩
    simp only [uncomp, hmem_c, ↓reduceDIte]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
  have hmem_compact_idxOf : ∀ i (hi : i ∈ φ.compact.vars),
      φ.vars.idxOf (φ.vars[i]'(CNF.mem_vars_compact_lt φ hi)) = i := by
    intro i hi
    simp only [CNF.compact, CNF.vars, CNF.relabel, List.mem_map, List.mem_flatten] at hi
    obtain ⟨l, ⟨c, ⟨c₀, hc₀, rfl⟩, hl⟩, rfl⟩ := hi
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    have hv₀ : l₀.1 ∈ φ.vars :=
      List.mem_map.2 ⟨l₀, List.mem_flatten.2 ⟨c₀, hc₀, hl₀⟩, rfl⟩
    simp only [Prod.map, id_eq] at hv₀ ⊢
    change φ.vars.idxOf (φ.vars[φ.vars.idxOf l₀.1]'(List.idxOf_lt_length_of_mem hv₀)) =
      φ.vars.idxOf l₀.1
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hv₀)]
  have huncomp_inj : Function.Injective uncomp := by
    intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ φ.compact.vars <;> by_cases h2 : i₂ ∈ φ.compact.vars
    · simp only [uncomp, h1, h2, ↓reduceDIte] at heq
      have e1 := hmem_compact_idxOf i₁ h1
      have e2 := hmem_compact_idxOf i₂ h2
      rw [heq] at e1
      exact e1.symm.trans e2
    · simp only [uncomp, h1, h2, ↓reduceDIte] at heq
      have hlt := hltB _ (List.getElem_mem (CNF.mem_vars_compact_lt φ h1))
      omega
    · simp only [uncomp, h1, h2, ↓reduceDIte] at heq
      have hlt := hltB _ (List.getElem_mem (CNF.mem_vars_compact_lt φ h2))
      omega
    · simp only [uncomp, h1, h2, ↓reduceDIte] at heq
      omega
  have hmap_clause : ∀ c ∈ φ,
      ((Clause.relabel φ.vars.idxOf c).toFormula).subst (var ∘ uncomp) = c.toFormula := by
    intro c hc
    have hinj_c : ∀ l₁ ∈ c, ∀ l₂ ∈ c,
        (φ.vars.idxOf l₁.1, l₁.2) = (φ.vars.idxOf l₂.1, l₂.2) → l₁ = l₂ := by
      intro l₁ hl₁ l₂ hl₂ heq
      rcases Prod.mk.inj heq with ⟨hv, hb⟩
      have hv1 : l₁.1 ∈ φ.vars := List.mem_map.2 ⟨l₁, List.mem_flatten.2 ⟨c, hc, hl₁⟩, rfl⟩
      have hv2 : l₂.1 ∈ φ.vars := List.mem_map.2 ⟨l₂, List.mem_flatten.2 ⟨c, hc, hl₂⟩, rfl⟩
      have h1 := congrArg uncomp hv
      rw [huncomp_idxOf _ hv1, huncomp_idxOf _ hv2] at h1
      exact Prod.ext h1 hb
    have hdedup : (Clause.relabel φ.vars.idxOf c).dedup = Clause.relabel φ.vars.idxOf c.dedup := by
      have haux : ∀ l : Clause ℕ, (∀ a ∈ l, ∀ b ∈ l,
          (φ.vars.idxOf a.1, a.2) = (φ.vars.idxOf b.1, b.2) → a = b) →
          (l.map fun x => (φ.vars.idxOf x.1, x.2)).dedup =
            l.dedup.map fun x => (φ.vars.idxOf x.1, x.2) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
          intro hloc
          have hih := ih fun x hx y hy hxy => hloc x (List.mem_cons_of_mem _ hx)
            y (List.mem_cons_of_mem _ hy) hxy
          by_cases ha : a ∈ l
          · have ham : (φ.vars.idxOf a.1, a.2) ∈ l.map (fun x => (φ.vars.idxOf x.1, x.2)) :=
              List.mem_map.2 ⟨a, ha, rfl⟩
            rw [List.map_cons, List.dedup_cons_of_mem ham, List.dedup_cons_of_mem ha, hih]
          · have hnam : (φ.vars.idxOf a.1, a.2) ∉ l.map (fun x => (φ.vars.idxOf x.1, x.2)) := by
              intro hm
              obtain ⟨b, hb, hba⟩ := List.mem_map.1 hm
              exact ha (hloc b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hba ▸ hb)
            rw [List.map_cons, List.dedup_cons_of_notMem hnam, List.dedup_cons_of_notMem ha,
              List.map_cons, hih]
      have hfun : Prod.map φ.vars.idxOf id = fun x : Literal ℕ => (φ.vars.idxOf x.1, x.2) := by
        funext ⟨_, _⟩; rfl
      rw [Clause.relabel, hfun]
      exact haux c hinj_c
    have hsubst_imps : ∀ (Δ : List (Formula ℕ)) (ψ : Formula ℕ),
        (imps Δ ψ).subst (var ∘ uncomp) =
          imps (Δ.map (Proposition.subst (var ∘ uncomp))) (ψ.subst (var ∘ uncomp)) := by
      intro Δ ψ
      induction Δ with
      | nil => rfl
      | cons a Δ ih =>
        change Proposition.imp (a.subst (var ∘ uncomp)) ((imps Δ ψ).subst (var ∘ uncomp)) = _
        rw [ih]; rfl
    rw [Clause.toFormula, Clause.toFormula, hdedup, hsubst_imps]
    change imps _ ⊥ = imps _ ⊥
    congr 1
    simp only [Clause.relabel, List.map_map]
    refine List.map_congr_left fun l hl => ?_
    have hl' : l ∈ c := List.mem_dedup.1 hl
    have hvl : l.1 ∈ φ.vars := List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl'⟩, rfl⟩
    rcases l with ⟨v, b⟩
    cases b
    · change var (uncomp (φ.vars.idxOf v)) = var v
      rw [huncomp_idxOf v hvl]
    · change Proposition.imp (var (uncomp (φ.vars.idxOf v))) ⊥ = Proposition.imp (var v) ⊥
      rw [huncomp_idxOf v hvl]
  obtain ⟨L, hL, hbot, hsize⟩ := h
  have hL' := hL.mapAtoms huncomp_inj
  have hΓeq : (φ.compact.map Clause.toFormula).map (Proposition.subst (var ∘ uncomp)) =
      φ.map Clause.toFormula := by
    simp only [CNF.compact, CNF.relabel, List.map_map]
    exact List.map_congr_left fun c hc => hmap_clause c hc
  rw [hΓeq] at hL'
  refine ⟨L.map (Proposition.subst (var ∘ uncomp)), hL',
    List.mem_map_of_mem (f := Proposition.subst (var ∘ uncomp)) hbot, ?_⟩
  rw [proofSize_map_var]
  exact hsize

/-! #### Sized `Frege` schema toolkit, list connectives, and constant circuit-trace proofs -/

/-- Any truth-table tautology `T : Formula (Fin k)` yields a constant `C` such that every
substitution instance `T.subst f` (with `(f i).size ≤ M`) has a closed `Frege` proof of symbol
size at most `C * max 1 M`. -/
private theorem frege_schema_size {k : ℕ} (T : Formula (Fin k))
    (hT : ∀ σ : Fin k → Bool, T.eval σ = true) :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (f : Fin k → Formula V) (M : ℕ),
      (∀ i, (f i).size ≤ M) →
      ∃ L, Frege.IsProof Γ L ∧ T.subst f ∈ L ∧ proofSize L ≤ C * max 1 M := by
  obtain ⟨L₀, hL₀, hmem₀⟩ := Frege.exists_isProof_iff_forall_eval (Γ := []).2 (fun σ _ => hT σ)
  exact ⟨proofSize L₀, fun Γ f M hM =>
    ⟨L₀.map (Proposition.subst f), (frege_isProof_subst f hL₀).mono (List.nil_subset Γ),
      List.mem_map_of_mem hmem₀, proofSize_map_subst_le hM L₀⟩⟩

private theorem frege_mp {V : Type*} {Γ L₁ L₂ : List (Formula V)} {A B : Formula V}
    (hL₁ : Frege.IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : Frege.IsProof Γ L₂) (hm₂ : imp A B ∈ L₂) :
    ∃ L, Frege.IsProof Γ L ∧ B ∈ L ∧ proofSize L ≤ proofSize L₁ + proofSize L₂ + B.size :=
  ⟨_, (hL₁.append hL₂).mp (List.mem_append_right _ hm₁) (List.mem_append_left _ hm₂),
    List.mem_cons_self, by simp only [proofSize_cons, proofSize_append]; omega⟩

private theorem frege_mp2 {V : Type*} {Γ L₁ L₂ L₃ : List (Formula V)} {A B C : Formula V}
    (hL₁ : Frege.IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : Frege.IsProof Γ L₂) (hm₂ : B ∈ L₂)
    (hL₃ : Frege.IsProof Γ L₃) (hm₃ : imp A (imp B C) ∈ L₃) :
    ∃ L, Frege.IsProof Γ L ∧ C ∈ L ∧
      proofSize L ≤ proofSize L₁ + proofSize L₂ + proofSize L₃ + B.size + 2 * C.size + 1 := by
  obtain ⟨P₁, hP₁, hmP₁, hsz₁⟩ := frege_mp hL₁ hm₁ hL₃ hm₃
  obtain ⟨P₂, hP₂, hmP₂, hsz₂⟩ := frege_mp hL₂ hm₂ hP₁ hmP₁
  exact ⟨P₂, hP₂, hmP₂, by simp only [Proposition.size] at hsz₁; omega⟩

private theorem frege_mp3 {V : Type*} {Γ L₁ L₂ L₃ L₄ : List (Formula V)} {A B C D : Formula V}
    (hL₁ : Frege.IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : Frege.IsProof Γ L₂) (hm₂ : B ∈ L₂)
    (hL₃ : Frege.IsProof Γ L₃) (hm₃ : C ∈ L₃)
    (hL₄ : Frege.IsProof Γ L₄) (hm₄ : imp A (imp B (imp C D)) ∈ L₄) :
    ∃ L, Frege.IsProof Γ L ∧ D ∈ L ∧
      proofSize L ≤ proofSize L₁ + proofSize L₂ + proofSize L₃ + proofSize L₄ +
        B.size + 2 * C.size + 3 * D.size + 3 := by
  obtain ⟨P₁, hP₁, hmP₁, hsz₁⟩ := frege_mp2 hL₁ hm₁ hL₂ hm₂ hL₄ hm₄
  obtain ⟨P₂, hP₂, hmP₂, hsz₂⟩ := frege_mp hL₃ hm₃ hP₁ hmP₁
  exact ⟨P₂, hP₂, hmP₂, by simp only [Proposition.size] at hsz₁; omega⟩

private theorem frege_mp4 {V : Type*} {Γ L₁ L₂ L₃ L₄ L₅ : List (Formula V)}
    {A B C D E : Formula V}
    (hL₁ : Frege.IsProof Γ L₁) (hm₁ : A ∈ L₁)
    (hL₂ : Frege.IsProof Γ L₂) (hm₂ : B ∈ L₂)
    (hL₃ : Frege.IsProof Γ L₃) (hm₃ : C ∈ L₃)
    (hL₄ : Frege.IsProof Γ L₄) (hm₄ : D ∈ L₄)
    (hL₅ : Frege.IsProof Γ L₅) (hm₅ : imp A (imp B (imp C (imp D E))) ∈ L₅) :
    ∃ L, Frege.IsProof Γ L ∧ E ∈ L ∧
      proofSize L ≤ proofSize L₁ + proofSize L₂ + proofSize L₃ + proofSize L₄ +
        proofSize L₅ + B.size + 2 * C.size + 3 * D.size + 4 * E.size + 6 := by
  obtain ⟨P₁, hP₁, hmP₁, hsz₁⟩ := frege_mp3 hL₁ hm₁ hL₂ hm₂ hL₃ hm₃ hL₅ hm₅
  obtain ⟨P₂, hP₂, hmP₂, hsz₂⟩ := frege_mp hL₄ hm₄ hP₁ hmP₁
  exact ⟨P₂, hP₂, hmP₂, by simp only [Proposition.size] at hsz₁; omega⟩

private theorem scale_mul_le {x K M c B : ℕ} (hx : x ≤ K * M) (hM : M ≤ c * B) :
    x ≤ c * K * B := by
  calc x ≤ K * (c * B) := hx.trans (Nat.mul_le_mul_left K hM)
    _ = c * K * B := by ring

private theorem scale_mul_sq_coef_le {x C a b k c : ℕ}
    (hx : x ≤ C * a * b) (ha : a ≤ c) (hb : b ≤ k * c) :
    x ≤ k * C * c ^ 2 := by
  calc x ≤ C * (a * b) := by rw [← mul_assoc]; exact hx
    _ ≤ C * (c * (k * c)) := Nat.mul_le_mul_left C (Nat.mul_le_mul ha hb)
    _ = k * C * c ^ 2 := by ring

private theorem le_pow_of_pos {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) : N ≤ N ^ k := by
  simpa only [pow_one] using Nat.pow_le_pow_right hN hk

private theorem size_andList_le {V : Type*} (fs : List (Formula V)) :
    (andList fs).size ≤ proofSize fs + fs.length + 3 := by
  induction fs with
  | nil => simp [andList, Top.top, Proposition.verum, Bot.bot, Proposition.size]
  | cons φ fs ih =>
    simp only [andList, Proposition.size, proofSize_cons, List.length_cons]
    omega

private theorem size_orList_le {V : Type*} (fs : List (Formula V)) :
    (orList fs).size ≤ proofSize fs + fs.length + 1 := by
  induction fs with
  | nil => simp [orList, Bot.bot, Proposition.size]
  | cons φ fs ih =>
    simp only [orList, Proposition.size, proofSize_cons, List.length_cons]
    omega

/-- A closed `Frege` proof of `⊤` (`⊥ → ⊥`) in `≤ 45` symbols. -/
private theorem frege_top {V : Type*} (Γ : List (Formula V)) :
    ∃ L, Frege.IsProof Γ L ∧ (⊤ : Formula V) ∈ L ∧ proofSize L ≤ 45 := by
  have hK : Frege.IsAxiom (imp (⊥ : Formula V) (imp ⊥ ⊥)) := .k ⊥ ⊥
  have hK2 : Frege.IsAxiom (imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥)) := .k ⊥ (imp ⊥ ⊥)
  have hS : Frege.IsAxiom (imp (imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥))
      (imp (imp ⊥ (imp ⊥ ⊥)) (imp ⊥ ⊥))) := .s ⊥ (imp ⊥ ⊥) ⊥
  let L₁ : List (Formula V) := [imp (imp ⊥ (imp ⊥ ⊥)) (imp ⊥ ⊥),
    imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥),
    imp (imp (⊥ : Formula V) (imp (imp ⊥ ⊥) ⊥)) (imp (imp ⊥ (imp ⊥ ⊥)) (imp ⊥ ⊥))]
  have hL₁ : Frege.IsProof Γ L₁ :=
    ((Frege.IsProof.nil.ax hS).ax hK2).mp List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self)
  let L₂ : List (Formula V) := imp ⊥ ⊥ :: imp ⊥ (imp ⊥ ⊥) :: L₁
  have hL₂ : Frege.IsProof Γ L₂ :=
    (hL₁.ax hK).mp List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨L₂, hL₂, List.mem_cons_self, ?_⟩
  simp [L₂, L₁, proofSize, Bot.bot, Proposition.size]

/-- Given `Frege` proofs of every `φ ∈ fs`, build a `Frege` proof of `andList fs` by folding
`Frege.IsAxiom.andIntro` with symbol-size overhead `O(|fs| · (proofSize fs + |fs| + 3))`. -/
private theorem frege_andList_of_forall {V : Type*} {Γ : List (Formula V)}
    (fs : List (Formula V)) (M : ℕ)
    (hfs : ∀ φ ∈ fs, ∃ L, Frege.IsProof Γ L ∧ φ ∈ L ∧ proofSize L ≤ M) :
    ∃ L, Frege.IsProof Γ L ∧ andList fs ∈ L ∧
      proofSize L ≤ fs.length * (M + 10 * (proofSize fs + fs.length + 3)) + 45 := by
  induction fs with
  | nil =>
    obtain ⟨L, hL, htop, hsz⟩ := frege_top Γ
    exact ⟨L, hL, htop, by simpa using hsz⟩
  | cons φ fs ih =>
    obtain ⟨L₁, hL₁, hφ, hsz₁⟩ := hfs φ List.mem_cons_self
    obtain ⟨L₂, hL₂, htl, hsz₂⟩ := ih fun ψ hψ => hfs ψ (List.mem_cons_of_mem _ hψ)
    let base := L₂ ++ L₁
    have hbase : Frege.IsProof Γ base := hL₁.append hL₂
    have hφ_b : φ ∈ base := List.mem_append_right _ hφ
    have htl_b : andList fs ∈ base := List.mem_append_left _ htl
    have hax := hbase.ax (Frege.IsAxiom.andIntro φ (andList fs))
    have h1 := hax.mp (List.mem_cons_of_mem _ hφ_b) List.mem_cons_self
    have h2 := h1.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl_b)) List.mem_cons_self
    refine ⟨_, h2, List.mem_cons_self, ?_⟩
    have hsz_tl := size_andList_le fs
    have hstep : proofSize (Proposition.and φ (andList fs) :: imp (andList fs)
        (Proposition.and φ (andList fs)) ::
        imp φ (imp (andList fs) (Proposition.and φ (andList fs))) :: base) ≤
        proofSize L₁ + proofSize L₂ + 10 * (proofSize (φ :: fs) + (φ :: fs).length + 3) := by
      simp only [proofSize_cons, base, proofSize_append, Proposition.size, List.length_cons]
      omega
    have hmono : fs.length * (M + 10 * (proofSize fs + fs.length + 3)) ≤
        fs.length * (M + 10 * (proofSize (φ :: fs) + (φ :: fs).length + 3)) := by
      refine Nat.mul_le_mul_left _ ?_
      simp only [proofSize_cons, List.length_cons]
      omega
    calc proofSize _
        ≤ proofSize L₁ + proofSize L₂ + 10 * (proofSize (φ :: fs) + (φ :: fs).length + 3) :=
          hstep
      _ ≤ M + (fs.length * (M + 10 * (proofSize fs + fs.length + 3)) + 45) +
          10 * (proofSize (φ :: fs) + (φ :: fs).length + 3) := by omega
      _ ≤ (fs.length + 1) * (M + 10 * (proofSize (φ :: fs) + (φ :: fs).length + 3)) + 45 := by
          rw [Nat.add_mul, one_mul]; omega

private theorem eval_closed_arith {C K a b : ℕ} (hKC : K ≤ C) :
    C * (a + 1) ^ 2 + C * (b + 1) ^ 2 + K * (a + b + 2) ≤ C * (a + b + 2) ^ 2 := by
  have h1 : a + b + 2 ≤ 2 * (a + 1) * (b + 1) := by nlinarith
  have h2 : K * (a + b + 2) ≤ C * (2 * (a + 1) * (b + 1)) := Nat.mul_le_mul hKC h1
  have h3 : C * (a + 1) ^ 2 + C * (b + 1) ^ 2 + C * (2 * (a + 1) * (b + 1)) =
      C * (a + b + 2) ^ 2 := by ring
  omega

private theorem eval_closed_arith1 {C K a b : ℕ} (hKC : K ≤ C) :
    C * (a + 1) ^ 2 + K * (a + b + 2) ≤ C * (a + b + 2) ^ 2 := by
  have := eval_closed_arith (a := a) (b := b) hKC; omega

private theorem eval_closed_ax1 {V : Type*} {Γ LP : List (Formula V)} {P Q : Formula V}
    {C a b : ℕ} (h10 : 10 ≤ C) (hLP : Frege.IsProof Γ LP) (hmP : P ∈ LP)
    (hszP : proofSize LP ≤ C * (a + 1) ^ 2) (hax : Frege.IsAxiom (imp P Q))
    (hPsz : P.size ≤ a + 2) (hQsz : Q.size ≤ a + b + 3) :
    ∃ L, Frege.IsProof Γ L ∧ Q ∈ L ∧ proofSize L ≤ C * (a + b + 2) ^ 2 := by
  have hp := (hLP.ax hax).mp (List.mem_cons_of_mem _ hmP) List.mem_cons_self
  refine ⟨_, hp, List.mem_cons_self, ?_⟩
  refine (?_ : _ ≤ C * (a + 1) ^ 2 + 10 * (a + b + 2)).trans
    (eval_closed_arith1 (a := a) (b := b) h10)
  simp only [proofSize_cons, Proposition.size]; omega

private theorem eval_closed_sch1 {V : Type*} {Γ LP Ls : List (Formula V)} {P Q : Formula V}
    {C K a b : ℕ} (hLP : Frege.IsProof Γ LP) (hmP : P ∈ LP)
    (hszP : proofSize LP ≤ C * (a + 1) ^ 2) (hLs : Frege.IsProof Γ Ls) (hms : imp P Q ∈ Ls)
    (hszs : proofSize Ls ≤ K * (a + b + 1)) (hKC : K + 4 ≤ C) (hQsz : Q.size ≤ a + b + 3) :
    ∃ L, Frege.IsProof Γ L ∧ Q ∈ L ∧ proofSize L ≤ C * (a + b + 2) ^ 2 := by
  have hp := (hLP.append hLs).mp (List.mem_append_right _ hmP) (List.mem_append_left _ hms)
  refine ⟨_, hp, List.mem_cons_self, ?_⟩
  refine (?_ : _ ≤ C * (a + 1) ^ 2 + (K + 4) * (a + b + 2)).trans
    (eval_closed_arith1 (a := a) (b := b) hKC)
  simp only [proofSize_cons, proofSize_append]
  have hK : K * (a + b + 1) ≤ K * (a + b + 2) := Nat.mul_le_mul_left _ (by omega)
  have hmul : (K + 4) * (a + b + 2) = K * (a + b + 2) + 4 * (a + b + 2) := by ring
  omega

private theorem eval_closed_sch2 {V : Type*} {Γ LA LB Ls : List (Formula V)}
    {P₁ P₂ Q : Formula V} {C K a b : ℕ} (hLA : Frege.IsProof Γ LA) (hmA : P₁ ∈ LA)
    (hszA : proofSize LA ≤ C * (a + 1) ^ 2) (hLB : Frege.IsProof Γ LB) (hmB : P₂ ∈ LB)
    (hszB : proofSize LB ≤ C * (b + 1) ^ 2) (hLs : Frege.IsProof Γ Ls)
    (hms : imp P₁ (imp P₂ Q) ∈ Ls) (hszs : proofSize Ls ≤ K * (a + b + 1))
    (hKC : K + 10 ≤ C) (hP₂sz : P₂.size ≤ b + 2) (hQsz : Q.size ≤ a + b + 3) :
    ∃ L, Frege.IsProof Γ L ∧ Q ∈ L ∧ proofSize L ≤ C * (a + b + 2) ^ 2 := by
  have h1 := ((hLA.append hLB).append hLs).mp
    (List.mem_append_right _ (List.mem_append_right _ hmA)) (List.mem_append_left _ hms)
  have h2 := h1.mp
    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hmB)))
    List.mem_cons_self
  refine ⟨_, h2, List.mem_cons_self, ?_⟩
  refine (?_ : _ ≤ C * (a + 1) ^ 2 + C * (b + 1) ^ 2 + (K + 10) * (a + b + 2)).trans
    (eval_closed_arith (a := a) (b := b) hKC)
  simp only [proofSize_cons, proofSize_append, Proposition.size]
  have hK : K * (a + b + 1) ≤ K * (a + b + 2) := Nat.mul_le_mul_left _ (by omega)
  have hmul : (K + 10) * (a + b + 2) = K * (a + b + 2) + 10 * (a + b + 2) := by ring
  omega

/-- **Closed variable-free evaluation in `Frege`**: every variable-free formula `φ` (`φ.atoms = []`)
has a closed `Frege` proof of `φ` (when `φ` evaluates to `true`) or `¬φ` (when `φ` evaluates to
`false`) of symbol size `O(φ.size ^ 2)`. -/
private theorem exists_frege_eval_closed :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (φ : Formula V), φ.atoms = [] →
      ∃ L, Frege.IsProof Γ L ∧
        (if φ.eval (fun _ => false) then φ else Proposition.neg φ) ∈ L ∧
        proofSize L ≤ C * (φ.size + 1) ^ 2 := by
  have hsch := fun (T : Formula (Fin 2)) (hT : ∀ σ : Fin 2 → Bool, T.eval σ = true) =>
    frege_schema_size T hT
  obtain ⟨Ctf_and, hCtf_and⟩ := hsch
    (imp (Proposition.neg (var 1)) (Proposition.neg (.and (var 0) (var 1))))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨Cft_and, hCft_and⟩ := hsch
    (imp (Proposition.neg (var 0)) (Proposition.neg (.and (var 0) (var 1))))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨Cff_or, hCff_or⟩ := hsch
    (imp (Proposition.neg (var 0))
      (imp (Proposition.neg (var 1)) (Proposition.neg (.or (var 0) (var 1)))))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_or_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨CimpF, hCimpF⟩ := hsch
    (imp (Proposition.neg (var 0)) (imp (var 0) (var 1)))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨CimpTF, hCimpTF⟩ := hsch
    (imp (var 0) (imp (Proposition.neg (var 1)) (Proposition.neg (imp (var 0) (var 1)))))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  let C : ℕ := Ctf_and + Cft_and + Cff_or + CimpF + CimpTF + 50
  have h10 : 10 ≤ C := by dsimp only [C]; omega
  refine ⟨C, fun {V} Γ φ hφ => ?_⟩
  have hpair_le : ∀ (A B : Formula V) (i : Fin 2), (![A, B] i).size ≤ A.size + B.size + 1 :=
    fun A B i => by fin_cases i <;> simp <;> omega
  have hmax_ab : ∀ a b : ℕ, max 1 (a + b + 1) = a + b + 1 := fun a b => by omega
  induction φ with
  | atom v => simp [Proposition.atoms] at hφ
  | falsum =>
    obtain ⟨L, hL, htop, hsz⟩ := frege_top Γ
    exact ⟨L, hL, htop, by simp only [Proposition.size, C]; omega⟩
  | and A B ihA ihB =>
    simp only [Proposition.atoms, List.append_eq_nil_iff] at hφ
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA hφ.1
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB hφ.2
    rw [show (A.and B).size + 1 = A.size + B.size + 2 by simp only [Proposition.size]]
    cases hA : A.eval (fun _ => false)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hmA
      simp only [Proposition.eval_and_bool, hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Ls, hLs, hms, hszs⟩ := hCft_and Γ ![A, B] _ (hpair_le A B)
      exact eval_closed_sch1 hLA hmA hszA hLs hms (hmax_ab _ _ ▸ hszs) (by dsimp only [C]; omega)
        (by simp only [Proposition.size]; omega)
    · cases hB : B.eval (fun _ => false)
      · simp only [hB, Bool.false_eq_true, ↓reduceIte] at hmB
        simp only [Proposition.eval_and_bool, hA, hB, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        obtain ⟨Ls, hLs, hms, hszs⟩ := hCtf_and Γ ![A, B] _ (hpair_le A B)
        rw [show A.size + B.size + 2 = B.size + A.size + 2 by omega]
        exact eval_closed_sch1 hLB hmB hszB hLs hms
          (by rw [hmax_ab] at hszs; rwa [Nat.add_comm B.size A.size])
          (by dsimp only [C]; omega) (by simp only [Proposition.size]; omega)
      · simp only [hA, ↓reduceIte] at hmA; simp only [hB, ↓reduceIte] at hmB
        simp only [Proposition.eval_and_bool, hA, hB, Bool.and_true, ↓reduceIte]
        exact eval_closed_sch2 hLA hmA hszA hLB hmB hszB
          (Frege.IsProof.nil.ax (Frege.IsAxiom.andIntro A B)) List.mem_cons_self
          (K := 3) (by simp only [proofSize_cons, proofSize_nil, Proposition.size]; omega)
          (by dsimp only [C]; omega) (by omega) (by simp only [Proposition.size]; omega)
  | or A B ihA ihB =>
    simp only [Proposition.atoms, List.append_eq_nil_iff] at hφ
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA hφ.1
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB hφ.2
    rw [show (A.or B).size + 1 = A.size + B.size + 2 by simp only [Proposition.size]]
    cases hA : A.eval (fun _ => false)
    · cases hB : B.eval (fun _ => false)
      · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hmA
        simp only [hB, Bool.false_eq_true, ↓reduceIte] at hmB
        simp only [Proposition.eval_or_bool, hA, hB, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨Ls, hLs, hms, hszs⟩ := hCff_or Γ ![A, B] _ (hpair_le A B)
        exact eval_closed_sch2 hLA hmA hszA hLB hmB hszB hLs hms (hmax_ab _ _ ▸ hszs)
          (by dsimp only [C]; omega) (by simp only [Proposition.size]; omega)
          (by simp only [Proposition.size]; omega)
      · simp only [hB, ↓reduceIte] at hmB
        simp only [Proposition.eval_or_bool, hA, hB, Bool.false_or, ↓reduceIte]
        rw [show A.size + B.size + 2 = B.size + A.size + 2 by omega]
        exact eval_closed_ax1 h10 hLB hmB hszB (Frege.IsAxiom.orIntroR A B) (by omega)
          (by simp only [Proposition.size]; omega)
    · simp only [hA, ↓reduceIte] at hmA
      simp only [Proposition.eval_or_bool, hA, Bool.true_or, ↓reduceIte]
      exact eval_closed_ax1 h10 hLA hmA hszA (Frege.IsAxiom.orIntroL A B) (by omega)
        (by simp only [Proposition.size]; omega)
  | imp A B ihA ihB =>
    simp only [Proposition.atoms, List.append_eq_nil_iff] at hφ
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA hφ.1
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB hφ.2
    rw [show (A.imp B).size + 1 = A.size + B.size + 2 by simp only [Proposition.size]]
    cases hB : B.eval (fun _ => false)
    · cases hA : A.eval (fun _ => false)
      · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hmA
        simp only [Proposition.eval_imp_bool, hA, hB, Bool.not_false, Bool.true_or, ↓reduceIte]
        obtain ⟨Ls, hLs, hms, hszs⟩ := hCimpF Γ ![A, B] _ (hpair_le A B)
        exact eval_closed_sch1 hLA hmA hszA hLs hms (hmax_ab _ _ ▸ hszs) (by dsimp only [C]; omega)
          (by simp only [Proposition.size]; omega)
      · simp only [hA, ↓reduceIte] at hmA
        simp only [hB, Bool.false_eq_true, ↓reduceIte] at hmB
        simp only [Proposition.eval_imp_bool, hA, hB, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨Ls, hLs, hms, hszs⟩ := hCimpTF Γ ![A, B] _ (hpair_le A B)
        exact eval_closed_sch2 hLA hmA hszA hLB hmB hszB hLs hms (hmax_ab _ _ ▸ hszs)
          (by dsimp only [C]; omega) (by simp only [Proposition.size]; omega)
          (by simp only [Proposition.size]; omega)
    · simp only [hB, ↓reduceIte] at hmB
      simp only [Proposition.eval_imp_bool, hB, Bool.or_true, ↓reduceIte]
      rw [show A.size + B.size + 2 = B.size + A.size + 2 by omega]
      exact eval_closed_ax1 h10 hLB hmB hszB (Frege.IsAxiom.k B A) (by omega)
        (by simp only [Proposition.size]; omega)

private theorem mem_atoms_circuitExtLines_range {n g : ℕ} (p : Program Boolean.signature n g)
    {V : Type*} (w : Wire n g → V) {χ : Formula V} (hχ : χ ∈ circuitExtLines w p)
    {v : V} (hv : v ∈ χ.atoms) : ∃ u : Wire n g, v = w u := by
  induction p with
  | empty => rw [circuitExtLines_empty] at hχ; cases hχ
  | @gate k q line ih =>
    rw [circuitExtLines_gate] at hχ
    rcases List.mem_cons.1 hχ with rfl | hχ'
    · rcases mem_atoms_iff.1 hv with hv | hv
      · simp only [Proposition.atoms, List.mem_singleton] at hv
        exact ⟨.gate (Fin.last k), hv⟩
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula hv
        exact ⟨Wire.castSucc (line.wires a), ha⟩
    · obtain ⟨u, hu⟩ := ih (w ∘ Wire.castSucc) hχ'
      exact ⟨Wire.castSucc u, hu⟩

private theorem size_mem_circuitExtLines_le {n g : ℕ} (p : Program Boolean.signature n g)
    {V : Type*} (w : Wire n g → V) {χ : Formula V} (hχ : χ ∈ circuitExtLines w p) :
    χ.size ≤ 11 := by
  induction p with
  | empty => rw [circuitExtLines_empty] at hχ; cases hχ
  | @gate k q line ih =>
    rw [circuitExtLines_gate] at hχ
    rcases List.mem_cons.1 hχ with rfl | hχ'
    · have hg := size_gateFormula_le (w ∘ Wire.castSucc) line
      simp only [Formula.size_iff, Proposition.size]; omega
    · exact ih (w ∘ Wire.castSucc) hχ'

/-- **Concrete-input circuit-trace evaluation in `Frege`**: substituting every wire `w u` occurring
in `EF.circuitExtLines w p` by its exact concrete Boolean trace value `boolConst (p.trace x u)`
yields a conjunction `andList` provable in closed `Frege` of symbol size `O((g + 1) ^ 2)`. -/
theorem exists_frege_andList_subst_circuitExtLines :
    ∃ C : ℕ, ∀ {n g : ℕ} (p : Program Boolean.signature n g) {V : Type*}
        (w : Wire n g → V), Function.Injective w → ∀ (x : BitString n)
        (σ : V → Formula V),
        (∀ v, (σ v).size ≤ 3) →
        (∀ u, (∃ χ ∈ circuitExtLines w p, w u ∈ χ.atoms) →
          σ (w u) = boolConst (p.trace Boolean.interpretation x u)) →
        ∀ (Γ : List (Formula V)),
        ∃ L, Frege.IsProof Γ L ∧
          andList ((circuitExtLines w p).map (Proposition.subst σ)) ∈ L ∧
          proofSize L ≤ C * (g + 1) ^ 2 := by
  obtain ⟨Cev, hCev⟩ := exists_frege_eval_closed
  refine ⟨Cev * 34 ^ 2 + 500, fun {n g} p {V} w hw x σ hσ3 hσ Γ => ?_⟩
  have hmem_proof : ∀ ψ ∈ (circuitExtLines w p).map (Proposition.subst σ),
      ∃ L, Frege.IsProof Γ L ∧ ψ ∈ L ∧ proofSize L ≤ Cev * 34 ^ 2 := by
    intro ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
    have hvars_nil : (χ.subst σ).atoms = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun v hv => ?_
      rw [mem_atoms_subst_iff] at hv
      obtain ⟨a, ha, hva⟩ := hv
      obtain ⟨u, rfl⟩ := mem_atoms_circuitExtLines_range p w hχ ha
      rw [hσ u ⟨χ, hχ, ha⟩, atoms_boolConst] at hva
      cases hva
    have heval_true : (χ.subst σ).eval (fun _ => false) = true := by
      classical
      rw [eval_subst_bool]
      let τ : V → Bool := fun v =>
        if h : ∃ u : Wire n g, v = w u then p.trace Boolean.interpretation x h.choose else false
      have hagree : ∀ v ∈ χ.atoms, (σ v).eval (fun _ => false) = τ v := by
        intro v hv
        obtain ⟨u, rfl⟩ := mem_atoms_circuitExtLines_range p w hχ hv
        rw [hσ u ⟨χ, hχ, hv⟩, eval_boolConst]
        have hex : ∃ u' : Wire n g, w u = w u' := ⟨u, rfl⟩
        simp only [τ, hex, ↓reduceDIte]
        exact congrArg (p.trace Boolean.interpretation x) (hw hex.choose_spec)
      rw [Proposition.eval_congr hagree]
      refine (eval_circuitExtLines_iff_eq_trace w p (σ := τ)).2 (fun u => ?_) χ hχ
      have hex : ∃ u' : Wire n g, w u = w u' := ⟨u, rfl⟩
      simp only [τ, hex, ↓reduceDIte]
      have hcho : hex.choose = u := hw hex.choose_spec.symm
      rw [hcho]
      congr 1
      funext i
      have hexi : ∃ u' : Wire n g, w (.input i) = w u' := ⟨.input i, rfl⟩
      simp only [hexi, ↓reduceDIte]
      rw [hw hexi.choose_spec.symm, Program.trace_input]
    have hχ_sz : χ.size ≤ 11 := size_mem_circuitExtLines_le p w hχ
    have hsub_sz : (χ.subst σ).size ≤ 33 := by
      have h1 := size_subst_le hσ3 χ
      have hmax : max 1 3 = 3 := rfl
      rw [hmax] at h1; omega
    obtain ⟨L, hL, hm, hsz⟩ := hCev Γ (χ.subst σ) hvars_nil
    rw [heval_true] at hm
    exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))⟩
  obtain ⟨L, hL, hmem, hsz⟩ := frege_andList_of_forall _ (Cev * 34 ^ 2) hmem_proof
  refine ⟨L, hL, hmem, hsz.trans ?_⟩
  have hlen : ((circuitExtLines w p).map (Proposition.subst σ)).length = g := by
    rw [List.length_map, length_circuitExtLines]
  have hss : proofSize ((circuitExtLines w p).map (Proposition.subst σ)) ≤ 33 * g := by
    have h1 := proofSize_map_subst_le hσ3 (circuitExtLines w p)
    have h2 := proofSize_circuitExtLines_le w p
    have hmax : max 1 3 = 3 := rfl
    rw [hmax] at h1
    omega
  rw [hlen]
  have hstep : g * (Cev * 34 ^ 2 +
      10 * (proofSize ((circuitExtLines w p).map (Proposition.subst σ)) + g + 3)) ≤
      g * (Cev * 34 ^ 2 + 10 * (33 * g + g + 3)) := Nat.mul_le_mul_left g (by omega)
  have hq : g * (Cev * 34 ^ 2 + 10 * (33 * g + g + 3)) + 45 ≤
      (Cev * 34 ^ 2 + 500) * (g + 1) ^ 2 := by
    have h1 : g ≤ (g + 1) ^ 2 := by nlinarith
    have h2 : g * (Cev * 34 ^ 2) ≤ (Cev * 34 ^ 2) * (g + 1) ^ 2 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ h1
    nlinarith
  omega

/-! ### Part 2: Propositional Reflection Principles `RFN` & Reflection-Implies-Simulation -/

/-- Variable namespace for the propositional reflection principle `rfnFormula` on `m`-clause CNFs
over `n` variables and length-`L` proofs. -/
inductive RFNVar (n m L : ℕ) : Type
  /-- Positive occurrence of variable `i` in clause `j`. -/
  | pos (j : Fin m) (i : Fin n)
  /-- Negative occurrence of variable `i` in clause `j`. -/
  | neg (j : Fin m) (i : Fin n)
  /-- Truth assignment bit `α(i)`. -/
  | val (i : Fin n)
  /-- Bit `k` of the proof string `π : BitString L`. -/
  | proofBit (k : Fin L)
  /-- Internal gate wire `g` of the verifier circuit `V`. -/
  | gate (g : ℕ)
  /-- Fresh `EF` extension atoms. -/
  | ext (idx : ℕ)
  deriving DecidableEq

/-- Canonical injective embedding `RFNVar n m L → ℕ` sending `val i` to `i.val` (matching compact
CNF variables `0, …, n - 1` directly!). -/
@[expose] def RFNVar.toNat {n m L : ℕ} : RFNVar n m L → ℕ
  | .val i => i.val
  | .pos j i => n + Nat.pair 0 (Nat.pair j.val i.val)
  | .neg j i => n + Nat.pair 1 (Nat.pair j.val i.val)
  | .proofBit k => n + Nat.pair 2 k.val
  | .gate g => n + Nat.pair 3 g
  | .ext idx => n + Nat.pair 4 idx

private theorem natPair_tag_ne {n t₁ t₂ a b : ℕ} (hne : t₁ ≠ t₂)
    (h : n + Nat.pair t₁ a = n + Nat.pair t₂ b) : False := by
  have h1 : Nat.pair t₁ a = Nat.pair t₂ b := by omega
  exact hne (Nat.pair_eq_pair.1 h1).1

theorem RFNVar.toNat_injective {n m L : ℕ} :
    Function.Injective (RFNVar.toNat (n := n) (m := m) (L := L)) := by
  intro a b h
  cases a with
  | val i₁ =>
    cases b with
    | val i₂ => simp only [RFNVar.toNat] at h; exact congrArg RFNVar.val (Fin.ext h)
    | pos _ _ | neg _ _ | proofBit _ | gate _ | ext _ =>
      simp only [RFNVar.toNat] at h; have := i₁.isLt; omega
  | pos j₁ i₁ =>
    cases b with
    | val i₂ => simp only [RFNVar.toNat] at h; have := i₂.isLt; omega
    | pos j₂ i₂ =>
      simp only [RFNVar.toNat] at h
      have h1 : Nat.pair 0 (Nat.pair j₁.val i₁.val) = Nat.pair 0 (Nat.pair j₂.val i₂.val) := by
        omega
      have h2 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h1).2
      exact congrArg₂ RFNVar.pos (Fin.ext h2.1) (Fin.ext h2.2)
    | neg _ _ | proofBit _ | gate _ | ext _ =>
      simp only [RFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | neg j₁ i₁ =>
    cases b with
    | val i₂ => simp only [RFNVar.toNat] at h; have := i₂.isLt; omega
    | neg j₂ i₂ =>
      simp only [RFNVar.toNat] at h
      have h1 : Nat.pair 1 (Nat.pair j₁.val i₁.val) = Nat.pair 1 (Nat.pair j₂.val i₂.val) := by
        omega
      have h2 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h1).2
      exact congrArg₂ RFNVar.neg (Fin.ext h2.1) (Fin.ext h2.2)
    | pos _ _ | proofBit _ | gate _ | ext _ =>
      simp only [RFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | proofBit k₁ =>
    cases b with
    | val i₂ => simp only [RFNVar.toNat] at h; have := i₂.isLt; omega
    | proofBit k₂ =>
      simp only [RFNVar.toNat] at h
      have h1 : Nat.pair 2 k₁.val = Nat.pair 2 k₂.val := by omega
      exact congrArg RFNVar.proofBit (Fin.ext (Nat.pair_eq_pair.1 h1).2)
    | pos _ _ | neg _ _ | gate _ | ext _ =>
      simp only [RFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | gate g₁ =>
    cases b with
    | val i₂ => simp only [RFNVar.toNat] at h; have := i₂.isLt; omega
    | gate g₂ =>
      simp only [RFNVar.toNat] at h
      have h1 : Nat.pair 3 g₁ = Nat.pair 3 g₂ := by omega
      exact congrArg RFNVar.gate (Nat.pair_eq_pair.1 h1).2
    | pos _ _ | neg _ _ | proofBit _ | ext _ =>
      simp only [RFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | ext x₁ =>
    cases b with
    | val i₂ => simp only [RFNVar.toNat] at h; have := i₂.isLt; omega
    | ext x₂ =>
      simp only [RFNVar.toNat] at h
      have h1 : Nat.pair 4 x₁ = Nat.pair 4 x₂ := by omega
      exact congrArg RFNVar.ext (Nat.pair_eq_pair.1 h1).2
    | pos _ _ | neg _ _ | proofBit _ | gate _ =>
      simp only [RFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)

/-- Index arithmetic helper for `2 * (j * n + i) + 1 < 2 * m * n`. -/
theorem matNegIdx_lt {n m : ℕ} (j : Fin m) (i : Fin n) :
    2 * (j.val * n + i.val) + 1 < 2 * m * n := by
  have h1 : j.val * n + i.val < m * n := by
    calc j.val * n + i.val < j.val * n + n := by omega
      _ = (j.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n j.isLt
  have h2 : 2 * m * n = 2 * (m * n) := by ring
  omega

/-- Index arithmetic helper for `2 * (j * n + i) < 2 * m * n`. -/
theorem matPosIdx_lt {n m : ℕ} (j : Fin m) (i : Fin n) :
    2 * (j.val * n + i.val) < 2 * m * n :=
  Nat.lt_of_succ_lt (matNegIdx_lt j i)

/-- Flatten an `m`-clause CNF over `< n` variables into a `2 * m * n`-bit signed-literal matrix:
bit `2 * (j * n + i)` records `(i, true) ∈ φ[j]` and bit `2 * (j * n + i) + 1` records
`(i, false) ∈ φ[j]`. -/
@[expose] def cnfMatrixBits (n m : ℕ) (φ : CNF ℕ) : BitString (2 * m * n) :=
  fun idx =>
    let pairIdx := idx.val / 2
    let j := pairIdx / n
    let i := pairIdx % n
    let b := idx.val % 2 == 0
    decide ((i, b) ∈ φ.getD j [])

private theorem matPair_div_mod {j i n : ℕ} (hi : i < n) :
    (j * n + i) / n = j ∧ (j * n + i) % n = i := by
  have hn : 0 < n := by omega
  exact ⟨by rw [Nat.add_div_of_dvd_right (Nat.dvd_mul_left n j), Nat.mul_div_cancel _ hn,
      Nat.div_eq_of_lt hi, add_zero],
    by rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]⟩

private theorem cnfMatrixBits_pos {n m : ℕ} (φ : CNF ℕ) (j : Fin m) (i : Fin n) :
    cnfMatrixBits n m φ ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩ =
      decide ((i.val, true) ∈ φ.getD j.val []) := by
  obtain ⟨hq, hr⟩ := matPair_div_mod (j := j.val) i.isLt
  have hdiv : (2 * (j.val * n + i.val)) / 2 = j.val * n + i.val := by omega
  have hmod : ((2 * (j.val * n + i.val)) % 2 == 0) = true := beq_iff_eq.2 (by omega)
  simp only [cnfMatrixBits, hdiv, hq, hr, hmod]

private theorem cnfMatrixBits_neg {n m : ℕ} (φ : CNF ℕ) (j : Fin m) (i : Fin n) :
    cnfMatrixBits n m φ ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩ =
      decide ((i.val, false) ∈ φ.getD j.val []) := by
  obtain ⟨hq, hr⟩ := matPair_div_mod (j := j.val) i.isLt
  have hdiv : (2 * (j.val * n + i.val) + 1) / 2 = j.val * n + i.val := by omega
  have hmod : (((2 * (j.val * n + i.val) + 1) % 2) == 0) = false := beq_false_of_ne (by omega)
  simp only [cnfMatrixBits, hdiv, hq, hr, hmod]

/-- Decode a `2 * m * n`-bit signed-literal matrix back into a `CNF ℕ` of `m` clauses over
`0, …, n - 1`. -/
@[expose] def matrixBitsToCNF (n m : ℕ) (mbits : BitString (2 * m * n)) : CNF ℕ :=
  (List.finRange m).map fun j =>
    (List.finRange n).flatMap fun i =>
      (if mbits ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩ then [(i.val, true)] else []) ++
      (if mbits ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩ then [(i.val, false)] else [])

/-- Propositional formula asserting that truth assignment `val` satisfies clause `j` of the
bit-matrix `(pos, neg)`. -/
@[expose] def clauseSatFormula {n m L : ℕ} (j : Fin m) : Formula (RFNVar n m L) :=
  orList <| (List.finRange n).map fun i =>
    .or (.and (var (.pos j i)) (var (.val i)))
      (.and (var (.neg j i)) (Proposition.neg (var (.val i))))

/-- Propositional formula asserting that truth assignment `val` satisfies all `m` clauses of the
bit-matrix `(pos, neg)`. -/
@[expose] def cnfSatFormula (n m L : ℕ) : Formula (RFNVar n m L) :=
  andList <| (List.finRange m).map (clauseSatFormula (n := n) (m := m) (L := L))

/-- Exact Boolean semantics of `cnfSatFormula`: agrees with `(matrixBitsToCNF n m mbits).eval`. -/
theorem eval_cnfSatFormula {n m L : ℕ} (σ : RFNVar n m L → Bool) :
    (cnfSatFormula n m L).eval σ =
      (matrixBitsToCNF n m fun idx =>
        let p := idx.val / 2
        if hn : 0 < n then
          let j : Fin m := ⟨p / n, by
            have h2 : 2 * m * n = 2 * (m * n) := by ring
            have hp : p < m * n := by have := idx.isLt; omega
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
          let i : Fin n := ⟨p % n, Nat.mod_lt _ hn⟩
          if idx.val % 2 = 0 then σ (.pos j i) else σ (.neg j i)
        else false).eval (fun v => if hv : v < n then σ (.val ⟨v, hv⟩) else false) := by
  simp only [cnfSatFormula, eval_andList, List.all_map, CNF.eval, matrixBitsToCNF]
  refine List.all_congr rfl fun j => ?_
  simp only [Function.comp_def, clauseSatFormula, eval_orList, List.any_map, Clause.eval,
    List.any_flatMap]
  refine List.any_congr rfl fun i => ?_
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact i.elim0)
  obtain ⟨hq, hr⟩ := matPair_div_mod (j := j.val) i.isLt
  have hdiv0 : (2 * (j.val * n + i.val)) / 2 = j.val * n + i.val := by omega
  have hdiv1 : (2 * (j.val * n + i.val) + 1) / 2 = j.val * n + i.val := by omega
  have hmod0 : (2 * (j.val * n + i.val)) % 2 = 0 := by omega
  have hmod1 : (2 * (j.val * n + i.val) + 1) % 2 ≠ 0 := by omega
  simp only [hn, ↓reduceDIte, hmod0, hmod1, ↓reduceIte, hdiv0, hdiv1, hq, hr, Fin.eta,
    Proposition.neg, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_imp_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool]
  generalize σ (.pos j i) = p
  generalize σ (.neg j i) = q
  cases p <;> cases q <;> simp [Literal.eval, i.isLt]

/-- Wire naming for a De Morgan verifier circuit `V : Circuit Boolean.signature (2 * m * n + L) 1`
into `RFNVar n m L`. -/
@[expose] def rfnWire {n m L g : ℕ} : Wire (2 * m * n + L) g → RFNVar n m L
  | .gate k => .gate k.val
  | .input idx =>
    if h : idx.val < 2 * m * n then
      if hn : 0 < n then
        let p := idx.val / 2
        let j : Fin m := ⟨p / n, Nat.div_lt_of_lt_mul (by
          have h2 : 2 * m * n = 2 * (m * n) := by ring
          have : p < m * n := by omega
          rwa [mul_comm])⟩
        let i : Fin n := ⟨p % n, Nat.mod_lt _ hn⟩
        if idx.val % 2 = 0 then .pos j i else .neg j i
      else .ext 0
    else .proofBit ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩

theorem rfnWire_injective {n m L g : ℕ} :
    Function.Injective (rfnWire (n := n) (m := m) (L := L) (g := g)) := by
  intro u₁ u₂ h
  cases u₁ with
  | gate k₁ =>
    cases u₂ with
    | gate k₂ =>
      simp only [rfnWire, RFNVar.gate.injEq] at h
      exact congrArg Wire.gate (Fin.ext h)
    | input idx₂ =>
      simp only [rfnWire] at h
      split_ifs at h
  | input idx₁ =>
    cases u₂ with
    | gate k₂ =>
      simp only [rfnWire] at h
      split_ifs at h
    | input idx₂ =>
      simp only [rfnWire] at h
      by_cases h1 : idx₁.val < 2 * m * n <;> by_cases h2 : idx₂.val < 2 * m * n
      · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
        simp only [h1, h2, hn, ↓reduceDIte] at h
        have hrec : idx₁.val / 2 / n = idx₂.val / 2 / n →
            idx₁.val / 2 % n = idx₂.val / 2 % n → idx₁.val % 2 = idx₂.val % 2 →
            (Wire.input idx₁ : Wire (2 * m * n + L) g) = Wire.input idx₂ := by
          intro hj' hi' hmod
          have h1d := Nat.div_add_mod (idx₁.val / 2) n
          have h2d := Nat.div_add_mod (idx₂.val / 2) n
          rw [hj', hi'] at h1d
          exact congrArg Wire.input (Fin.ext (by omega))
        by_cases he1 : idx₁.val % 2 = 0 <;> by_cases he2 : idx₂.val % 2 = 0
        · simp only [he1, he2, ↓reduceIte, RFNVar.pos.injEq] at h
          exact hrec (congrArg Fin.val h.1) (congrArg Fin.val h.2) (by omega)
        · simp only [he1, he2, ↓reduceIte] at h; cases h
        · simp only [he1, he2, ↓reduceIte] at h; cases h
        · simp only [he1, he2, ↓reduceIte, RFNVar.neg.injEq] at h
          exact hrec (congrArg Fin.val h.1) (congrArg Fin.val h.2) (by omega)
      · simp only [h1, h2, ↓reduceDIte] at h
        split_ifs at h
      · simp only [h1, h2, ↓reduceDIte] at h
        split_ifs at h
      · simp only [h1, h2, ↓reduceDIte, RFNVar.proofBit.injEq] at h
        have h' := congrArg Fin.val h
        dsimp only at h'
        exact congrArg Wire.input (Fin.ext (by omega))

/-- A De Morgan circuit `V : Circuit Boolean.signature (2 * m * n + L) 1` is a **sound verifier
circuit for `UNSAT`** at parameters `(n, m, L)` if whenever `V` accepts `(mbits, π)`, the encoded
CNF `matrixBitsToCNF n m mbits` is unsatisfiable. -/
@[expose] def IsSoundVerifierCircuit (n m L : ℕ)
    (V : Circuit Boolean.signature (2 * m * n + L) 1) : Prop :=
  ∀ (mbits : BitString (2 * m * n)) (π : BitString L),
    V.eval Boolean.interpretation (Fin.append mbits π) 0 = true →
      ¬ (matrixBitsToCNF n m mbits).Satisfiable

/-- A **polynomial-size sound verifier circuit family** for a Cook–Reckhow proof system
`P : ProofSystem encCNF UNSAT` [Cook1975; KrajicekPudlak1989]: for every `(n, m, L)`, provides a
sound De Morgan circuit `circuit n m L` of size bounded by a fixed polynomial `sizePoly` in
`n + m + L`, together with a polynomial witness-length bound `witnessPoly` such that every
`P`-proof `π` of a CNF whose compacted form has `m` clauses and variables `< n` admits an accepted
witness bitstring `w : BitString L` with `L ≤ witnessPoly.eval (n + m + π.length)`. -/
structure VerifierCircuitFamily (P : ProofSystem encCNF UNSAT) where
  /-- The verifier circuit for `m`-clause CNFs over `n` variables and length-`L` witnesses. -/
  circuit (n m L : ℕ) : Circuit Boolean.signature (2 * m * n + L) 1
  /-- Polynomial bound on `(circuit n m L).size` in `n + m + L`. -/
  sizePoly : Polynomial ℕ
  /-- Polynomial bound on the accepted witness length `L` in `n + m + π.length`. -/
  witnessPoly : Polynomial ℕ
  /-- Every circuit in the family has size at most `sizePoly.eval (n + m + L)`. -/
  size_le (n m L : ℕ) : (circuit n m L).size ≤ sizePoly.eval (n + m + L)
  /-- Soundness: accepting `(mbits, w)` certifies `matrixBitsToCNF n m mbits` is unsatisfiable. -/
  sound (n m L : ℕ) : IsSoundVerifierCircuit n m L (circuit n m L)
  /-- Completeness for `P`: every `P`-proof `π` whose compacted CNF has `m` clauses over `< n`
  variables has an accepted witness `w : BitString L` with `L ≤ witnessPoly.eval (n + m + |π|)`. -/
  complete (n m : ℕ) (π : List Bool) :
    (P π).compact.length = m →
    (∀ v ∈ (P π).compact.vars, v < n) →
    ∃ (L : ℕ) (w : BitString L), L ≤ witnessPoly.eval (n + m + π.length) ∧
      (circuit n m L).eval Boolean.interpretation
        (Fin.append (cnfMatrixBits n m (P π).compact) w) 0 = true

/-- **The propositional reflection principle `rfnFormula V`** for a De Morgan verifier circuit `V`
[Cook1975; KrajicekPudlak1989]: asserts that no truth assignment simultaneously satisfies `V`'s
circuit wire-extension equations, makes `V`'s output wire `true`, and satisfies the encoded CNF
`cnfSatFormula n m`. -/
@[expose] def rfnFormula {n m L : ℕ} (V : Circuit Boolean.signature (2 * m * n + L) 1) :
    Formula (RFNVar n m L) :=
  imp (andList (circuitExtLines (rfnWire (n := n) (m := m) (L := L) (g := V.size)) V.program))
    (imp (var (rfnWire (n := n) (m := m) (L := L) (g := V.size) (V.outputs 0)))
      (imp (cnfSatFormula n m L) ⊥))

/-- **`rfnFormula V` is a genuine propositional tautology** whenever `V` is a sound verifier circuit
for `UNSAT`. -/
theorem eval_rfnFormula_eq_true {n m L : ℕ} {V : Circuit Boolean.signature (2 * m * n + L) 1}
    (hV : IsSoundVerifierCircuit n m L V) (σ : RFNVar n m L → Bool) :
    (rfnFormula V).eval σ = true := by
  simp only [rfnFormula, Proposition.eval_imp_bool, eval_andList, Proposition.eval_atom_bool,
    Proposition.eval_bot_bool, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hExt : (circuitExtLines (rfnWire (n := n) (m := m) (L := L) (g := V.size))
      V.program).all (fun χ => χ.eval σ) = true
  · right
    by_cases hOut : σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (V.outputs 0)) = true
    · right
      have hExt' : ∀ χ ∈ circuitExtLines (rfnWire (n := n) (m := m) (L := L) (g := V.size))
          V.program, χ.eval σ = true := List.all_eq_true.1 hExt
      have hEval : σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (V.outputs 0)) =
          V.eval Boolean.interpretation
            (fun i => σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input i))) 0 :=
        (eval_circuitExtLines_iff_eq_trace (rfnWire (n := n) (m := m) (L := L) (g := V.size))
          V.program).1 hExt' (V.outputs 0)
      rw [hOut] at hEval
      let mbits : BitString (2 * m * n) := fun idx =>
        σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input (Fin.castAdd L idx)))
      let π : BitString L := fun k =>
        σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input (Fin.natAdd (2 * m * n) k)))
      have hApp : (fun i : Fin (2 * m * n + L) =>
          σ (rfnWire (n := n) (m := m) (L := L) (g := V.size) (.input i))) =
          Fin.append mbits π := by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [mbits]
        · simp [π]
      rw [hApp] at hEval
      have hUnsat := hV mbits π hEval.symm
      rw [eval_cnfSatFormula]
      have hMatEq : (fun idx : Fin (2 * m * n) =>
          let p := idx.val / 2
          if hn : 0 < n then
            let j : Fin m := ⟨p / n, by
              have h2 : 2 * m * n = 2 * (m * n) := by ring
              have hp : p < m * n := by have := idx.isLt; omega
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let i : Fin n := ⟨p % n, Nat.mod_lt _ hn⟩
            if idx.val % 2 = 0 then σ (.pos j i) else σ (.neg j i)
          else false) = mbits := by
        funext idx
        simp only [mbits, rfnWire, Fin.val_castAdd, idx.isLt, ↓reduceDIte]
        split_ifs with hn he
        · rfl
        · rfl
        · exfalso; have hlt := idx.isLt; have h0 : n = 0 := by omega
          subst h0; simp at hlt
      rw [hMatEq]
      by_contra hSat
      have hSat' : (matrixBitsToCNF n m mbits).eval
          (fun v => if hv : v < n then σ (.val ⟨v, hv⟩) else false) = true :=
        Bool.eq_true_of_not_eq_false hSat
      exact hUnsat ⟨_, hSat'⟩
    · left; exact Bool.eq_false_iff.2 hOut
  · left; exact Bool.eq_false_iff.2 hExt

/-- **`EF` has polynomial-size proofs of reflection** for a verifier circuit family `V` if
`rfnFormula (V.circuit n m L)` has an `EF` proof of symbol size bounded by a polynomial in
`n + m + L`. -/
@[expose] def HasPolyReflection {P : ProofSystem encCNF UNSAT} (V : VerifierCircuitFamily P) :
    Prop :=
  ∃ p : Polynomial ℕ, ∀ n m L : ℕ,
    DerivableInSize ([] : List (Formula (RFNVar n m L))) (rfnFormula (V.circuit n m L))
      (p.eval (n + m + L))

/-! #### Unconditional extraction of polynomial-size sound verifier circuits for any `P` -/

/-- Pure Boolean verifier checking that `(P π).compact` has `m` clauses, all variables `< n`, and
agrees clause-by-clause with the `2 * m * n`-bit signed-literal matrix `mbits`. -/
private def checkCompactMatrix (P : ProofSystem encCNF UNSAT)
    (p : (ℕ × ℕ) × (List Bool × List Bool)) : Bool :=
  let n := p.1.1
  let m := p.1.2
  let mbits := p.2.1
  let π := p.2.2
  let φ := (P.toFun π).compact
  (φ.length == m) &&
    (φ.all fun c => c.all fun l => decide (l.1 < n)) &&
    (List.range m).all fun j =>
      let c := φ.getD j []
      (List.range n).all fun i =>
        (decide ((i, true) ∈ c) == mbits.getD (2 * (j * n + i)) false) &&
        (decide ((i, false) ∈ c) == mbits.getD (2 * (j * n + i) + 1) false)

private theorem computableInPolyTime_checkCompactMatrix (P : ProofSystem encCNF UNSAT) :
    ComputableInPolyTime (checkCompactMatrix P)
      (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBool := by
  let encIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  have hP : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => P.toFun p.2.2)
      encIn encCNF := P.computable.comp (by fun_prop)
  have hφ : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => (P.toFun p.2.2).compact)
      encIn (encCNFOver encUnary) := (CNF.isPolyTime_compact encNat).comp hP
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.1)
      encIn encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.2)
      encIn encUnary := by fun_prop
  have hmb : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.2.1)
      encIn encBits := by fun_prop
  have hlen : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => (P.toFun p.2.2).compact.length == p.1.2)
      encIn encBool :=
    unary_beq (CNF.computableInPolyTime_length hφ) hm
  have hlt_all : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        (P.toFun p.2.2).compact.all fun c => c.all fun l => decide (l.1 < p.1.1))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hφ ?_
    refine ComputableInPolyTime.allWithInput (snd encIn (encClause encUnary)) ?_
    exact unary_lt' (by fun_prop) (hn.comp (by fun_prop))
  have hmat_all : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        (List.range p.1.2).all fun j =>
          let c := (P.toFun p.2.2).compact.getD j []
          (List.range p.1.1).all fun i =>
            (decide ((i, true) ∈ c) == p.2.1.getD (2 * (j * p.1.1 + i)) false) &&
            (decide ((i, false) ∈ c) == p.2.1.getD (2 * (j * p.1.1 + i) + 1) false))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hm) ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (hn.comp (fst encIn encUnary))) ?_
    have hc : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ =>
          (P.toFun x.1.1.2.2).compact.getD x.1.2 [])
        (encProd (encProd encIn encUnary) encUnary) (encClause encUnary) :=
      ComputableInPolyTime.listGetDWithInput (hφ.comp (by fun_prop)) (by fun_prop) []
    have hi : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ => x.2)
        (encProd (encProd encIn encUnary) encUnary) encUnary := by fun_prop
    have hj : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ => x.1.2)
        (encProd (encProd encIn encUnary) encUnary) encUnary := by fun_prop
    have hn' : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ => x.1.1.1.1)
        (encProd (encProd encIn encUnary) encUnary) encUnary := hn.comp (by fun_prop)
    have hmb' : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ => x.1.1.2.1)
        (encProd (encProd encIn encUnary) encUnary) encBits := hmb.comp (by fun_prop)
    have hidx0 : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ => 2 * (x.1.2 * x.1.1.1.1 + x.2))
        (encProd (encProd encIn encUnary) encUnary) encUnary :=
      unary_mul' (const 2) (unary_add' (unary_mul' hj hn') hi)
    have hidx1 : ComputableInPolyTime
        (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ =>
          2 * (x.1.2 * x.1.1.1.1 + x.2) + 1)
        (encProd (encProd encIn encUnary) encUnary) encUnary :=
      unary_add' hidx0 (const 1)
    have hpol : ∀ (b : Bool) (idxFn : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ → ℕ),
        ComputableInPolyTime idxFn (encProd (encProd encIn encUnary) encUnary) encUnary →
        ComputableInPolyTime
          (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ =>
            decide ((x.2, b) ∈ (P.toFun x.1.1.2.2).compact.getD x.1.2 []) ==
              x.1.1.2.1.getD (idxFn x) false)
          (encProd (encProd encIn encUnary) encUnary) encBool := by
      intro b idxFn hidx
      have hmem := ComputableInPolyTime.decide_mem hc (hi.prod (const b))
      have hbit := ComputableInPolyTime.bitsGetDWithInput hmb' hidx false
      have hfn : (fun x : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ =>
          decide ((x.2, b) ∈ (P.toFun x.1.1.2.2).compact.getD x.1.2 []) ==
            x.1.1.2.1.getD (idxFn x) false) =
          (fun x => decide (decide ((x.2, b) ∈ (P.toFun x.1.1.2.2).compact.getD x.1.2 []) =
            x.1.1.2.1.getD (idxFn x) false)) := by
        funext x; cases decide ((x.2, b) ∈ (P.toFun x.1.1.2.2).compact.getD x.1.2 []) <;>
          cases x.1.1.2.1.getD (idxFn x) false <;> rfl
      rw [hfn]
      exact decide_eq' hmem hbit
    exact bool_and' (hpol true _ hidx0) (hpol false _ hidx1)
  unfold checkCompactMatrix
  exact bool_and' (bool_and' hlen hlt_all) hmat_all

private theorem checkCompactMatrix_sound {P : ProofSystem encCNF UNSAT} {n m L : ℕ}
    {mbits : BitString (2 * m * n)} {π : BitString L}
    (h : checkCompactMatrix P ((n, m), (List.ofFn mbits, List.ofFn π)) = true) :
    ¬ (matrixBitsToCNF n m mbits).Satisfiable := by
  simp only [checkCompactMatrix, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hvars⟩, hmat⟩ := h
  intro hsat
  obtain ⟨σ, hσ⟩ := hsat
  have hunsat : ¬ (P.toFun (List.ofFn π)).compact.Satisfiable := by
    rw [CNF.satisfiable_compact]
    exact P.mem (List.ofFn π)
  refine hunsat ⟨σ, (CNF.eval_eq_true_iff σ _).2 fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hjm : j < m := hlen ▸ hj
  have hclause_sat : ((matrixBitsToCNF n m mbits)[j]'(by simp [matrixBitsToCNF, hjm])).eval σ =
      true :=
    (CNF.eval_eq_true_iff σ _).1 hσ _ (List.getElem_mem _)
  rw [Clause.eval_eq_true_iff] at hclause_sat ⊢
  obtain ⟨⟨v, b⟩, hvmem, hveval⟩ := hclause_sat
  simp only [matrixBitsToCNF, List.getElem_map, List.getElem_finRange, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_append] at hvmem
  obtain ⟨i, hmem_i⟩ := hvmem
  have hpair := hmat j hjm i.val i.isLt
  have hgetD : (P.toFun (List.ofFn π)).compact.getD j [] = (P.toFun (List.ofFn π)).compact[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [hgetD] at hpair
  have hpol : ∀ {idx : ℕ} {hlt : idx < 2 * m * n} {pol : Bool},
      (v, b) ∈ (if mbits ⟨idx, hlt⟩ then [(i.val, pol)] else []) →
      (decide ((i.val, pol) ∈ (P.toFun (List.ofFn π)).compact[j]) =
        (List.ofFn mbits).getD idx false) →
      ∃ l ∈ (P.toFun (List.ofFn π)).compact[j], σ l.1 = l.2 := by
    intro idx hlt pol hmem heq
    split_ifs at hmem with hbit
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      have hb : (List.ofFn mbits).getD idx false = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])]
        simpa using hbit
      rw [hb] at heq
      exact ⟨(i.val, b), of_decide_eq_true heq, hveval⟩
    · cases hmem
  rcases hmem_i with hT | hF
  · exact hpol hT hpair.1
  · exact hpol hF hpair.2

private theorem checkCompactMatrix_complete (P : ProofSystem encCNF UNSAT) (n m L : ℕ)
    (π : BitString L)
    (hlen : (P (List.ofFn π)).compact.length = m)
    (hvars : ∀ v ∈ (P (List.ofFn π)).compact.vars, v < n) :
    checkCompactMatrix P ((n, m), (List.ofFn (cnfMatrixBits n m (P (List.ofFn π)).compact),
      List.ofFn π)) = true := by
  simp only [checkCompactMatrix, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  refine ⟨⟨hlen, fun c hc l hl =>
      hvars l.1 (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl⟩, rfl⟩)⟩,
    fun j hjm i hin => ?_⟩
  let jf : Fin m := ⟨j, hjm⟩
  let ifin : Fin n := ⟨i, hin⟩
  constructor
  · conv_rhs =>
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using matPosIdx_lt jf ifin)]
    simpa [Option.getD_some, List.getElem_ofFn, jf, ifin] using
      (cnfMatrixBits_pos (P (List.ofFn π)).compact jf ifin).symm
  · conv_rhs =>
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using matNegIdx_lt jf ifin)]
    simpa [Option.getD_some, List.getElem_ofFn, jf, ifin] using
      (cnfMatrixBits_neg (P (List.ofFn π)).compact jf ifin).symm

/-- **Unconditional polynomial-size sound verifier circuits for every Cook–Reckhow proof system**:
every `P : ProofSystem encCNF UNSAT` admits a `VerifierCircuitFamily P` via
`Cslib.Circuits.Boolean.PPoly.exists_of_polyTime` and
`Cslib.Circuits.Boolean.complexity_substitute_le`. -/
theorem exists_verifierCircuitFamily_of_proofSystem (P : ProofSystem encCNF UNSAT) :
    Nonempty (VerifierCircuitFamily P) := by
  classical
  obtain ⟨Lang, hLang, hEq⟩ := PPoly.exists_of_polyTime (computableInPolyTime_checkCompactMatrix P)
  obtain ⟨cPoly, dPoly, hPoly⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hLang)
  let prefixOf (n m : ℕ) : List Bool := delimit (encProd encUnary encUnary (n, m))
  let totalLen (n m L : ℕ) : ℕ := (prefixOf n m).length + (2 * (2 * m * n) + 1 + L)
  let wiring (n m L : ℕ) : Fin (totalLen n m L) → Fin (2 * m * n + L) ⊕ Bool := fun j =>
    if h : j.val < (prefixOf n m).length then
      .inr ((prefixOf n m)[j.val]'h)
    else
      frameWiring (2 * m * n) L
        ⟨j.val - (prefixOf n m).length, by have := j.isLt; dsimp only [totalLen] at this; omega⟩
  have hwiring_eval : ∀ (n m L : ℕ) (mbits : BitString (2 * m * n)) (π : BitString L),
      List.ofFn (substitute (wiring n m L) (Fin.append mbits π)) =
        encProd (encProd encUnary encUnary) (encProd encBits encBits)
          ((n, m), (List.ofFn mbits, List.ofFn π)) := by
    intro n m L mbits π
    have hRHS : encProd (encProd encUnary encUnary) (encProd encBits encBits)
        ((n, m), (List.ofFn mbits, List.ofFn π)) =
        prefixOf n m ++ (delimit (List.ofFn mbits) ++ List.ofFn π) := by
      simp [encProd, prefixOf]
    rw [hRHS, ← ofFn_substitute_frameWiring mbits π]
    refine List.ext_getElem (by simp [totalLen]) fun j h1 h2 => ?_
    simp only [List.getElem_ofFn, substitute, wiring]
    by_cases hj : j < (prefixOf n m).length
    · rw [List.getElem_append_left hj]
      simp [hj]
    · rw [List.getElem_append_right (by omega)]
      simp only [hj, ↓reduceDIte, List.getElem_ofFn, substitute]
  have hcirc : ∀ n m L : ℕ, ∃ V : Circuit Boolean.signature (2 * m * n + L) 1,
      V.size ≤ cPoly * (totalLen n m L + 1) ^ dPoly + 2 ∧
      ∀ (mbits : BitString (2 * m * n)) (π : BitString L),
        V.eval Boolean.interpretation (Fin.append mbits π) 0 =
          checkCompactMatrix P ((n, m), (List.ofFn mbits, List.ofFn π)) := by
    intro n m L
    have hcomp := (complexity_substitute_le (f := Lang.slice (totalLen n m L)) (wiring n m L)).trans
      (Nat.add_le_add_right (hPoly (totalLen n m L)) 2)
    obtain ⟨V, hVcomp, hVsize⟩ :=
      (complexity_le_iff (I := interpretation)
        (f := single (fun x => Lang.slice (totalLen n m L) (substitute (wiring n m L) x)))).1 hcomp
    refine ⟨V, hVsize, fun mbits π => ?_⟩
    have hV0 := congrFun (hVcomp (Fin.append mbits π)) 0
    rw [hV0, single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff, hwiring_eval, hEq]
  choose V hVsize hVeval using hcirc
  have htotal_le : ∀ n m L : ℕ, totalLen n m L ≤ 6 * (n + m + L + 1) ^ 2 := by
    intro n m L
    have hpref : (prefixOf n m).length = 2 * (2 * n + 1 + m) + 1 := by
      simp only [prefixOf, encProd_apply, encUnary_apply, length_delimit, List.length_append,
        List.length_replicate]
    dsimp only [totalLen]
    rw [hpref]
    nlinarith
  let sizePoly : Polynomial ℕ := .C cPoly * (.C 6 * (.X + 1) ^ 2 + 1) ^ dPoly + .C 2
  refine ⟨⟨V, sizePoly, Polynomial.X, fun n m L => (hVsize n m L).trans ?_,
      fun n m L mbits π hacc => ?_, fun n m π hlen hvars => ?_⟩⟩
  · simp only [sizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left cPoly
        (Nat.pow_le_pow_left (Nat.add_le_add_right (htotal_le n m L) 1) _)) 2
  · rw [hVeval n m L mbits π] at hacc
    exact checkCompactMatrix_sound hacc
  · let w : BitString π.length := fun k => π[k.val]'k.isLt
    have hw : List.ofFn w = π := List.ofFn_getElem
    refine ⟨π.length, w, by simp, ?_⟩
    rw [hVeval n m π.length]
    have hcomp := checkCompactMatrix_complete P n m π.length w (by rwa [hw]) (by rwa [hw])
    simpa [hw] using hcomp

/-! #### Deriving `(cnfSatFormula n m).subst σ` from `φ.map Clause.toFormula` in `Frege` -/

/-- From `¬(orList fs)` derive `¬a` for any `a ∈ fs` in `O(|fs| · (orList fs).size)` symbols. -/
private theorem exists_frege_not_orList_imp_not_mem :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (fs : List (Formula V)) {a : Formula V},
      a ∈ fs →
      ∃ L, Frege.IsProof Γ L ∧
        imp (Proposition.neg (orList fs)) (Proposition.neg a) ∈ L ∧
        proofSize L ≤ C * (fs.length + 1) * ((orList fs).size + 1) := by
  obtain ⟨C₁, hC₁⟩ := frege_schema_size (k := 2)
    (imp (Proposition.neg (.or (var 0) (var 1))) (Proposition.neg (var 0)))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_or_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨C₂, hC₂⟩ := frege_schema_size (k := 2)
    (imp (Proposition.neg (.or (var 0) (var 1))) (Proposition.neg (var 1)))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_or_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨C₃, hC₃⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (var 1)) (imp (imp (var 1) (var 2)) (imp (var 0) (var 2))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  refine ⟨C₁ + C₂ + 2 * C₃ + 20, fun {V} Γ fs => ?_⟩
  induction fs with
  | nil => intro _ ha; cases ha
  | cons φ fs ih =>
    intro a ha
    have hsz_hd : φ.size ≤ (orList (φ :: fs)).size := by
      simp only [orList, Proposition.size]; omega
    have hsz_tl : (orList fs).size ≤ (orList (φ :: fs)).size := by
      simp only [orList, Proposition.size]; omega
    rcases List.mem_cons.1 ha with ha_eq | ha'
    · subst ha_eq
      obtain ⟨L, hL, hm, hsz⟩ := hC₁ Γ ![a, orList fs] (orList (a :: fs)).size
        (fun i => by fin_cases i <;> simpa using ‹_›)
      have hm' : imp (Proposition.neg (orList (a :: fs))) (Proposition.neg a) ∈ L := hm
      refine ⟨L, hL, hm', ?_⟩
      have hmax : max 1 (orList (a :: fs)).size ≤ (orList (a :: fs)).size + 1 := by omega
      have h1 : proofSize L ≤ C₁ * ((orList (a :: fs)).size + 1) :=
        hsz.trans (Nat.mul_le_mul_left _ hmax)
      have h2 : C₁ ≤ (C₁ + C₂ + 2 * C₃ + 20) * ((a :: fs).length + 1) := by
        simp only [List.length_cons]; nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    · obtain ⟨L₁, hL₁, hm₁, hsz₁⟩ := hC₂ Γ ![φ, orList fs] (orList (φ :: fs)).size
        (fun i => by fin_cases i <;> simpa using ‹_›)
      obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := ih ha'
      have hsz_a : a.size ≤ (orList fs).size := size_le_orList ha'
      let M : ℕ := (orList (φ :: fs)).size + 2
      obtain ⟨L₃, hL₃, hm₃, hsz₃⟩ := hC₃ Γ
        ![Proposition.neg (orList (φ :: fs)), Proposition.neg (orList fs), Proposition.neg a] M
        (fun i => by
          fin_cases i
          · simp [M, Proposition.neg, Bot.bot, Proposition.size]
          · simp [M, Proposition.neg, Bot.bot, Proposition.size]; omega
          · simp [M, Proposition.neg, Bot.bot, Proposition.size]; omega)
      have hm₁' : imp (Proposition.neg (orList (φ :: fs))) (Proposition.neg (orList fs)) ∈ L₁ := hm₁
      have hm₃' : imp (imp (Proposition.neg (orList (φ :: fs))) (Proposition.neg (orList fs)))
          (imp (imp (Proposition.neg (orList fs)) (Proposition.neg a))
            (imp (Proposition.neg (orList (φ :: fs))) (Proposition.neg a))) ∈ L₃ := hm₃
      obtain ⟨L, hL, hm, hsz⟩ := frege_mp2 hL₁ hm₁' hL₂ hm₂ hL₃ hm₃'
      refine ⟨L, hL, hm, ?_⟩
      have hL1' : proofSize L₁ ≤ C₂ * ((orList (φ :: fs)).size + 1) :=
        hsz₁.trans (Nat.mul_le_mul_left _ (by omega))
      have hL3' : proofSize L₃ ≤ 2 * C₃ * ((orList (φ :: fs)).size + 1) :=
        scale_mul_le hsz₃ (by dsimp only [M]; omega)
      have hL2' : proofSize L₂ ≤ (C₁ + C₂ + 2 * C₃ + 20) * (fs.length + 1) *
          ((orList (φ :: fs)).size + 1) :=
        hsz₂.trans (Nat.mul_le_mul_left _ (by omega))
      simp only [List.length_cons]
      have hadd : (C₁ + C₂ + 2 * C₃ + 20) * (fs.length + 1 + 1) * ((orList (φ :: fs)).size + 1) =
          (C₁ + C₂ + 2 * C₃ + 20) * (fs.length + 1) * ((orList (φ :: fs)).size + 1) +
            C₁ * ((orList (φ :: fs)).size + 1) + C₂ * ((orList (φ :: fs)).size + 1) +
            2 * C₃ * ((orList (φ :: fs)).size + 1) + 20 * ((orList (φ :: fs)).size + 1) := by ring
      simp only [Proposition.size] at hsz
      omega

/-- From hypothesis `c.toFormula`, derive `(clauseSatFormula j).subst σ` in `O((n + 1) ^ 3)`
`Frege` symbols when `c` has variables `< n` and `σ` substitutes the exact matrix bits of `c`. -/
private theorem exists_frege_clauseSat_of_clause :
    ∃ C : ℕ, ∀ {n m L : ℕ} (j : Fin m) (c : Clause ℕ) (Γ : List (Formula ℕ))
      (σ : RFNVar n m L → Formula ℕ),
      c.toFormula ∈ Γ →
      (∀ l ∈ c, l.1 < n) →
      (∀ i : Fin n, σ (.pos j i) = boolConst (decide ((i.val, true) ∈ c))) →
      (∀ i : Fin n, σ (.neg j i) = boolConst (decide ((i.val, false) ∈ c))) →
      (∀ i : Fin n, σ (.val i) = var i.val) →
      ∃ P, Frege.IsProof Γ P ∧ (clauseSatFormula j).subst σ ∈ P ∧
        proofSize P ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Cor, hCor⟩ := exists_frege_not_orList_imp_not_mem
  obtain ⟨Cp, hCp⟩ := frege_schema_size (k := 2)
    (imp (Proposition.neg (.or (.and ⊤ (var 0)) (var 1))) (Proposition.neg (var 0)))
    (fun σ => by
      simp only [Proposition.neg, Top.top, Proposition.verum, Proposition.eval_imp_bool,
        Proposition.eval_or_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨Cn, hCn⟩ := frege_schema_size (k := 2)
    (imp (Proposition.neg (.or (var 0) (.and ⊤ (Proposition.neg (var 1))))) (var 1))
    (fun σ => by
      simp only [Proposition.neg, Top.top, Proposition.verum, Proposition.eval_imp_bool,
        Proposition.eval_or_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨Ctr, hCtr⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (var 1)) (imp (imp (var 1) (var 2)) (imp (var 0) (var 2))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  let C_lit : ℕ := 200 * (Cor + Cp + Cn + Ctr + 20)
  refine ⟨10 * C_lit + 500, fun {n m L} j c Γ σ hcΓ hvars hpos hneg hval => ?_⟩
  let S : Formula ℕ := (clauseSatFormula j).subst σ
  let items : List (Formula ℕ) := (List.finRange n).map fun i =>
    .or (.and (boolConst (decide ((i.val, true) ∈ c))) (var i.val))
      (.and (boolConst (decide ((i.val, false) ∈ c))) (Proposition.neg (var i.val)))
  have hSeq : S = orList items := by
    simp only [S, clauseSatFormula, subst_orList, items, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    change Proposition.or (Proposition.and (σ (.pos j i)) (σ (.val i)))
      (Proposition.and (σ (.neg j i)) (Proposition.neg (σ (.val i)))) = _
    rw [hpos i, hneg i, hval i]
  have hSsize : S.size ≤ 20 * n + 1 := by
    rw [hSeq]
    have h1 := size_orList_le items
    have hlen : items.length = n := by simp [items]
    have hss : proofSize items ≤ 19 * n := by
      have hall : ∀ φ ∈ items, φ.size ≤ 19 := by
        intro φ hφ
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
        have hb1 := size_boolConst_le (V := ℕ) (decide ((i.val, true) ∈ c))
        have hb2 := size_boolConst_le (V := ℕ) (decide ((i.val, false) ∈ c))
        simp only [Proposition.size]
        omega
      have hsum : ∀ xs : List (Formula ℕ), (∀ φ ∈ xs, φ.size ≤ 19) →
          proofSize xs ≤ 19 * xs.length := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a xs ih =>
          have h1 := hxs a List.mem_cons_self
          have h2 := ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
          simp only [proofSize_cons, List.length_cons]; omega
      exact (hsum items hall).trans (by rw [hlen])
    omega
  have hlit_pf : ∀ l ∈ c, ∃ P, Frege.IsProof Γ P ∧
      imp (Proposition.neg S) l.negFormula ∈ P ∧ proofSize P ≤ C_lit * (n + 1) ^ 2 := by
    intro l hl
    rcases l with ⟨v, b⟩
    have hv : v < n := hvars (v, b) hl
    let i : Fin n := ⟨v, hv⟩
    let item_i : Formula ℕ :=
      .or (.and (boolConst (decide ((i.val, true) ∈ c))) (var i.val))
        (.and (boolConst (decide ((i.val, false) ∈ c))) (Proposition.neg (var i.val)))
    have hitem_mem : item_i ∈ items := List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    obtain ⟨L₁, hL₁, hm₁, hsz₁⟩ := hCor Γ items hitem_mem
    rw [← hSeq] at hm₁
    have hitem_sz : item_i.size ≤ 19 := by
      have hb1 := size_boolConst_le (V := ℕ) (decide ((i.val, true) ∈ c))
      have hb2 := size_boolConst_le (V := ℕ) (decide ((i.val, false) ∈ c))
      simp only [item_i, Proposition.size]; omega
    have hstep2 : ∃ L₂, Frege.IsProof Γ L₂ ∧
        imp (Proposition.neg item_i) (Literal.negFormula (v, b)) ∈ L₂ ∧
        proofSize L₂ ≤ (Cp + Cn) * 20 := by
      have hmax20 : max 1 20 = 20 := rfl
      cases b
      · have hdF : decide ((i.val, false) ∈ c) = true := decide_eq_true hl
        let A := Proposition.and (boolConst (decide ((i.val, true) ∈ c))) (var v)
        obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := hCn Γ ![A, var v] 20 (fun idx => by
          fin_cases idx
          · have hb := size_boolConst_le (V := ℕ) (decide ((i.val, true) ∈ c))
            change A.size ≤ 20; simp only [A, Proposition.size]; omega
          · simp [Proposition.size])
        have heq : (imp (Proposition.neg (.or (var 0) (.and ⊤ (Proposition.neg (var 1)))))
            (var 1)).subst ![A, var v] =
            imp (Proposition.neg item_i) (Literal.negFormula (v, false)) := by
          simp only [item_i, i, hdF, boolConst, ↓reduceIte, Literal.negFormula, Bool.false_eq_true,
            A]
          rfl
        rw [hmax20] at hsz₂
        exact ⟨L₂, hL₂, heq ▸ hm₂, hsz₂.trans (by omega)⟩
      · have hdT : decide ((i.val, true) ∈ c) = true := decide_eq_true hl
        let B := Proposition.and (boolConst (decide ((i.val, false) ∈ c))) (Proposition.neg (var v))
        obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := hCp Γ ![var v, B] 20 (fun idx => by
          fin_cases idx
          · simp [Proposition.size]
          · have hb := size_boolConst_le (V := ℕ) (decide ((i.val, false) ∈ c))
            change B.size ≤ 20; simp only [B, Proposition.size]; omega)
        have heq : (imp (Proposition.neg (.or (.and ⊤ (var 0)) (var 1)))
            (Proposition.neg (var 0))).subst ![var v, B] =
            imp (Proposition.neg item_i) (Literal.negFormula (v, true)) := by
          simp only [item_i, i, hdT, boolConst, ↓reduceIte, Literal.negFormula, B]
          rfl
        rw [hmax20] at hsz₂
        exact ⟨L₂, hL₂, heq ▸ hm₂, hsz₂.trans (by omega)⟩
    obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := hstep2
    let M := S.size + 25
    obtain ⟨L₃, hL₃, hm₃, hsz₃⟩ := hCtr Γ
      ![Proposition.neg S, Proposition.neg item_i, Literal.negFormula (v, b)] M (fun idx => by
        fin_cases idx
        · simp [M, Proposition.neg, Bot.bot, Proposition.size]
        · simp [M, Proposition.neg, Bot.bot, Proposition.size]; omega
        · cases b <;> simp [M, Literal.negFormula, Proposition.neg, Bot.bot, Proposition.size])
    have hm₃' : imp (imp (Proposition.neg S) (Proposition.neg item_i))
        (imp (imp (Proposition.neg item_i) (Literal.negFormula (v, b)))
          (imp (Proposition.neg S) (Literal.negFormula (v, b)))) ∈ L₃ := hm₃
    obtain ⟨P, hP, hmP, hszP⟩ := frege_mp2 hL₁ hm₁ hL₂ hm₂ hL₃ hm₃'
    refine ⟨P, hP, hmP, ?_⟩
    have hlen_items : items.length = n := by simp [items]
    have h1 : proofSize L₁ ≤ 20 * Cor * (n + 1) ^ 2 :=
      scale_mul_sq_coef_le (by rw [← hSeq, hlen_items] at hsz₁; exact hsz₁) le_rfl (by omega)
    have h2 : proofSize L₂ ≤ 20 * (Cp + Cn) * (n + 1) ^ 2 := by
      have := Nat.one_le_pow 2 (n + 1) (by omega)
      calc proofSize L₂ ≤ (Cp + Cn) * 20 := hsz₂
        _ = 20 * (Cp + Cn) * 1 := by ring
        _ ≤ 20 * (Cp + Cn) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ this
    have h3 : proofSize L₃ ≤ 26 * Ctr * (n + 1) ^ 2 :=
      scale_mul_le hsz₃ (Nat.max_le.2 ⟨by nlinarith, by dsimp only [M]; nlinarith⟩)
    have hneg_sz : (Literal.negFormula (v, b)).size ≤ 3 := by
      cases b <;> simp [Literal.negFormula, Proposition.neg, Bot.bot, Proposition.size]
    simp only [Proposition.size] at hszP
    have h5 : (20 * Cor + 20 * (Cp + Cn) + 26 * Ctr + 100) * (n + 1) ^ 2 ≤
        C_lit * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [C_lit]; omega)
    have h6 : 20 * Cor * (n + 1) ^ 2 + 20 * (Cp + Cn) * (n + 1) ^ 2 +
        26 * Ctr * (n + 1) ^ 2 + 100 * (n + 1) ^ 2 =
        (20 * Cor + 20 * (Cp + Cn) + 26 * Ctr + 100) * (n + 1) ^ 2 := by ring
    nlinarith
  have hdedup_le : c.dedup.length ≤ 2 * n := by
    have hsub : c.dedup.toFinset ⊆ Finset.range n ×ˢ ({false, true} : Finset Bool) := by
      intro l hl
      have hlc : l ∈ c := List.mem_dedup.1 (List.mem_toFinset.1 hl)
      simp [Finset.mem_product, Finset.mem_range, hvars l hlc]
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (List.nodup_dedup c), Finset.card_product,
      Finset.card_range] at hcard
    have hbool : ({false, true} : Finset Bool).card = 2 := by decide
    rw [hbool] at hcard
    omega
  have hlit_sz : ∀ l : Literal ℕ, l.negFormula.size ≤ 3 := fun ⟨_, bl⟩ => by
    cases bl <;> simp [Literal.negFormula, Proposition.neg, Bot.bot, Proposition.size]
  have himps_sz : ∀ ds : List (Literal ℕ),
      (imps (ds.map Literal.negFormula) ⊥).size ≤ 4 * ds.length + 1 := by
    intro ds
    induction ds with
    | nil => simp [Bot.bot, Proposition.size]
    | cons l ds ih2 =>
      have hl := hlit_sz l
      simp only [List.map_cons, imps_cons, Proposition.size, List.length_cons] at ih2 ⊢
      omega
  have hpeel : ∀ (Δ : List (Literal ℕ)),
      (∀ l ∈ Δ, l ∈ c) →
      ∀ (P : List (Formula ℕ)),
        Frege.IsProof Γ P → imp (Proposition.neg S) (imps (Δ.map Literal.negFormula) ⊥) ∈ P →
        ∃ Q, Frege.IsProof Γ Q ∧ imp (Proposition.neg S) ⊥ ∈ Q ∧
          proofSize Q ≤ proofSize P + Δ.length * (C_lit * (n + 1) ^ 2 +
            200 * (n + 1) + 40 * (Δ.length + 1)) := by
    intro Δ
    induction Δ with
    | nil =>
      intro _ P hP hmem
      exact ⟨P, hP, hmem, by simp⟩
    | cons a Δ ih =>
      intro hsub P hP hmem
      obtain ⟨Pa, hPa, hma, hsza⟩ := hlit_pf a (hsub a List.mem_cons_self)
      let rest : Formula ℕ := imps (Δ.map Literal.negFormula) ⊥
      have hrest_sz : rest.size ≤ 4 * Δ.length + 1 := himps_sz Δ
      have ha_sz : a.negFormula.size ≤ 3 := hlit_sz a
      obtain ⟨P', hP', hmP', hszP'⟩ := frege_mp2 hP hmem hPa hma
        (Frege.IsProof.nil.ax (Frege.IsAxiom.s (Proposition.neg S) a.negFormula rest))
        List.mem_cons_self
      obtain ⟨Q, hQ, hmQ, hszQ⟩ := ih (fun l hl => hsub l (List.mem_cons_of_mem _ hl)) P' hP' hmP'
      refine ⟨Q, hQ, hmQ, ?_⟩
      simp only [proofSize_cons, proofSize_nil, Proposition.size, Proposition.neg,
        Bot.bot] at hszP'
      have hmono : Δ.length * (C_lit * (n + 1) ^ 2 + 200 * (n + 1) + 40 * (Δ.length + 1)) ≤
          Δ.length * (C_lit * (n + 1) ^ 2 + 200 * (n + 1) + 40 * (Δ.length + 1 + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [List.length_cons]
      have hring : (proofSize P + C_lit * (n + 1) ^ 2 + 200 * (n + 1) + 40 * (Δ.length + 1 + 1)) +
          Δ.length * (C_lit * (n + 1) ^ 2 + 200 * (n + 1) + 40 * (Δ.length + 1 + 1)) =
          proofSize P + (Δ.length + 1) * (C_lit * (n + 1) ^ 2 + 200 * (n + 1) +
            40 * (Δ.length + 1 + 1)) := by ring
      omega
  obtain ⟨P₀, hP₀, hmP₀, hszP₀⟩ := frege_mp (Frege.IsProof.nil.hyp hcΓ) List.mem_cons_self
    (Frege.IsProof.nil.ax (Frege.IsAxiom.k c.toFormula (Proposition.neg S))) List.mem_cons_self
  obtain ⟨Q, hQ, hmQ, hszQ⟩ := hpeel c.dedup (fun l hl => List.mem_dedup.1 hl) P₀ hP₀ hmP₀
  obtain ⟨R, hR, hmR, hszR⟩ := frege_mp hQ hmQ (Frege.IsProof.nil.ax (Frege.IsAxiom.dne S))
    List.mem_cons_self
  refine ⟨R, hR, hmR, ?_⟩
  have hcsz : c.toFormula.size ≤ 4 * c.dedup.length + 1 := himps_sz c.dedup
  simp only [proofSize_cons, proofSize_nil, Proposition.size, Proposition.neg, Bot.bot]
    at hszP₀ hszR
  have hpeel_le : c.dedup.length * (C_lit * (n + 1) ^ 2 + 200 * (n + 1) +
      40 * (c.dedup.length + 1)) ≤ (2 * n) * (C_lit * (n + 1) ^ 2 + 280 * (n + 1)) :=
    Nat.mul_le_mul hdedup_le (by omega)
  have hpow13 : n + 1 ≤ (n + 1) ^ 3 := le_pow_of_pos (by omega) (by omega)
  have hpow23 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (2 * n) * (C_lit * (n + 1) ^ 2) ≤ (2 * C_lit) * (n + 1) ^ 3 := by
    calc (2 * n) * (C_lit * (n + 1) ^ 2) = (2 * C_lit) * (n * (n + 1) ^ 2) := by ring
      _ ≤ (2 * C_lit) * ((n + 1) * (n + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = (2 * C_lit) * (n + 1) ^ 3 := by ring
  have h4000 : 4000 ≤ C_lit := by dsimp only [C_lit]; omega
  nlinarith

private theorem mem_atoms_rfnFormula_val {n m L : ℕ}
    {V : Circuit Boolean.signature (2 * m * n + L) 1}
    (hm : 0 < m) (i : Fin n) : RFNVar.val i ∈ (rfnFormula V).atoms := by
  simp only [rfnFormula, Proposition.atoms, List.mem_append]
  right; right; left
  simp only [cnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and]
  refine ⟨_, ⟨⟨0, hm⟩, rfl⟩, ?_⟩
  simp only [clauseSatFormula, mem_atoms_orList_iff, List.mem_map, List.mem_finRange, true_and]
  exact ⟨_, ⟨i, rfl⟩, by simp [Proposition.atoms]⟩

private theorem mem_atoms_rfnFormula_pos {n m L : ℕ}
    {V : Circuit Boolean.signature (2 * m * n + L) 1}
    (j : Fin m) (i : Fin n) : RFNVar.pos j i ∈ (rfnFormula V).atoms := by
  simp only [rfnFormula, Proposition.atoms, List.mem_append]
  right; right; left
  simp only [cnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and]
  exact ⟨_, ⟨j, rfl⟩, by
    simp only [clauseSatFormula, mem_atoms_orList_iff, List.mem_map, List.mem_finRange, true_and]
    exact ⟨_, ⟨i, rfl⟩, by simp [Proposition.atoms]⟩⟩

private theorem mem_atoms_rfnFormula_neg {n m L : ℕ}
    {V : Circuit Boolean.signature (2 * m * n + L) 1}
    (j : Fin m) (i : Fin n) : RFNVar.neg j i ∈ (rfnFormula V).atoms := by
  simp only [rfnFormula, Proposition.atoms, List.mem_append]
  right; right; left
  simp only [cnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and]
  exact ⟨_, ⟨j, rfl⟩, by
    simp only [clauseSatFormula, mem_atoms_orList_iff, List.mem_map, List.mem_finRange, true_and]
    exact ⟨_, ⟨i, rfl⟩, by simp [Proposition.atoms]⟩⟩

/-- Relabel and weaken a closed `EF` proof on `RFNVar n m L` to hypotheses `φ.map Clause.toFormula`
and target `⊥`, using freshness of extension atoms from `val i ∈ tgt.atoms`. -/
private theorem ef_weaken_rfn_toNat {n m L : ℕ} {φ : CNF ℕ}
    {L' : List (Formula (RFNVar n m L))} {tgt : Formula (RFNVar n m L)}
    (hpf : IsProof [] tgt L')
    (hγ_sub : ∀ γ ∈ φ.map Clause.toFormula, ∀ u ∈ γ.atoms,
      ∃ i : Fin n, u = i.val ∧ RFNVar.val i ∈ tgt.atoms) :
    IsProof (φ.map Clause.toFormula) ⊥ (L'.map (Proposition.subst (var ∘ RFNVar.toNat))) := by
  induction hpf with
  | nil => exact .nil
  | hyp _ hψ _ => cases hψ
  | ax _ hax ih => exact ih.ax (isAxiom_subst _ hax)
  | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
  | @ext L₀ v ψ _ hvψ _ hvtgt hvL ih =>
    simp only [List.map_cons, subst_iff]
    refine ih.ext (fun h => hvψ (mem_atoms_subst_var_of_injective RFNVar.toNat_injective ψ v h))
      ?_ (by simp [Proposition.atoms]) ?_
    · intro γ hγ hvγ
      obtain ⟨i, hi_eq, hi_tgt⟩ := hγ_sub γ hγ v.toNat hvγ
      have hvi : v = .val i := RFNVar.toNat_injective hi_eq
      exact hvtgt (hvi ▸ hi_tgt)
    · intro χ' hχ' h
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
      exact hvL χ hχ (mem_atoms_subst_var_of_injective RFNVar.toNat_injective χ v h)

/-- Helper: every atom of `c.toFormula` occurs in `c`. -/
private theorem mem_vars_of_mem_vars_toFormula {c : Clause ℕ} {u : ℕ}
    (hu : u ∈ c.toFormula.atoms) : ∃ l ∈ c, u = l.1 := by
  have hcl : ∀ Δ : List (Literal ℕ), u ∈ (imps (Δ.map Literal.negFormula) ⊥).atoms →
      ∃ l ∈ Δ, u = l.1 := by
    intro Δ
    induction Δ with
    | nil => intro h; simp [Proposition.atoms] at h
    | cons l Δ ih =>
      intro h
      simp only [List.map_cons, imps_cons, Proposition.atoms, List.mem_append] at h
      rcases h with hl | hrest
      · rcases l with ⟨v, b⟩
        cases b
        · simp only [Literal.negFormula, Bool.false_eq_true, ↓reduceIte,
            Proposition.atoms, List.mem_singleton] at hl
          exact ⟨(v, false), List.mem_cons_self, hl⟩
        · simp only [Literal.negFormula, ↓reduceIte, Proposition.neg,
            Proposition.atoms, List.append_nil, List.mem_singleton] at hl
          exact ⟨(v, true), List.mem_cons_self, hl⟩
      · obtain ⟨l', hl', heq⟩ := ih hrest
        exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩
  obtain ⟨l, hl, rfl⟩ := hcl c.dedup hu
  exact ⟨l, List.mem_dedup.1 hl, rfl⟩

private theorem size_subst_clauseSat_items_le {n m L : ℕ} (τ : RFNVar n m L → Formula ℕ)
    (hτ3 : ∀ v, (τ v).size ≤ 3) :
    proofSize ((List.finRange m).map (fun j => (clauseSatFormula j).subst τ)) ≤
      m * (20 * n + 1) := by
  have hall : ∀ ψ ∈ (List.finRange m).map (fun j => (clauseSatFormula j).subst τ),
      ψ.size ≤ 20 * n + 1 := by
    intro ψ hψ
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    let items : List (Formula ℕ) := (List.finRange n).map fun i =>
      Proposition.or (Proposition.and (τ (.pos j i)) (τ (.val i)))
        (Proposition.and (τ (.neg j i)) (Proposition.neg (τ (.val i))))
    have hsub_or : (clauseSatFormula j).subst τ = orList items := by
      simp only [clauseSatFormula, subst_orList, items, List.map_map]
      rfl
    rw [hsub_or]
    have hle := size_orList_le items
    have hitem : ∀ φ ∈ items, φ.size ≤ 19 := by
      intro φ hφ
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
      have h1 := hτ3 (.pos j i)
      have h2 := hτ3 (.neg j i)
      have h3 := hτ3 (.val i)
      simp only [Proposition.size]; omega
    have hsum : ∀ xs : List (Formula ℕ), (∀ φ ∈ xs, φ.size ≤ 19) →
        proofSize xs ≤ 19 * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        have ha := hxs a List.mem_cons_self
        have hxs' := ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
        simp only [proofSize_cons, List.length_cons]; omega
    have hss := hsum items hitem
    have hlen : items.length = n := by simp [items]
    rw [hlen] at hle hss
    omega
  have hsum : ∀ xs : List (Formula ℕ), (∀ ψ ∈ xs, ψ.size ≤ 20 * n + 1) →
      proofSize xs ≤ xs.length * (20 * n + 1) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := hxs a List.mem_cons_self
      have hxs' := ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
      simp only [proofSize_cons, List.length_cons, Nat.add_mul, one_mul]; omega
  simpa only [List.length_map, List.length_finRange] using hsum _ hall

private theorem rfn_refute_arith {Ccirc Ccl Vsz m n S sL1 sM sLA sLB sLC sC : ℕ}
    (hsL1 : sL1 ≤ 3 * S) (hsM : sM ≤ sLA + sLB + sLC)
    (hsLA : sLA ≤ Ccirc * (Vsz + 1) ^ 2) (hsLB : sLB ≤ 45)
    (hsC : sC ≤ m * (20 * n + 1) + m + 3)
    (hsLC : sLC ≤ m * (Ccl * (n + 1) ^ 3 + 10 * (m * (20 * n + 1) + m + 3)) + 45) :
    1 + (sC + 2) + (3 + (sC + 2) + 1) + sM + sL1 ≤
      3 * S + (Ccirc + 20 * Ccl + 800) * ((Vsz + 1) ^ 2 + (m + 1) ^ 2 * (n + 1) ^ 3) := by
  have hmn_ge : 1 ≤ (m + 1) ^ 2 * (n + 1) ^ 3 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (by omega : 1 ≤ 3)
  have h1 : 10 * (m * (m * (20 * n + 1) + m + 3)) ≤ 250 * ((m + 1) ^ 2 * (n + 1) ^ 3) := by
    have ha : m * (20 * n + 1) + m + 3 ≤ 25 * (m + 1) * (n + 1) := by nlinarith
    have hb : m * (m * (20 * n + 1) + m + 3) ≤ 25 * (m + 1) ^ 2 * (n + 1) := by
      calc m * (m * (20 * n + 1) + m + 3) ≤ (m + 1) * (25 * (m + 1) * (n + 1)) :=
            Nat.mul_le_mul (by omega) ha
        _ = 25 * (m + 1) ^ 2 * (n + 1) := by ring
    have hd : 25 * (m + 1) ^ 2 * (n + 1) ≤ 25 * ((m + 1) ^ 2 * (n + 1) ^ 3) := by
      calc 25 * (m + 1) ^ 2 * (n + 1) = (25 * (m + 1) ^ 2) * (n + 1) := by ring
        _ ≤ (25 * (m + 1) ^ 2) * (n + 1) ^ 3 := Nat.mul_le_mul_left _ hpow3
        _ = 25 * ((m + 1) ^ 2 * (n + 1) ^ 3) := by ring
    omega
  have h2 : m * (Ccl * (n + 1) ^ 3) ≤ Ccl * ((m + 1) ^ 2 * (n + 1) ^ 3) := by
    have : m ≤ (m + 1) ^ 2 := by nlinarith
    calc m * (Ccl * (n + 1) ^ 3) = Ccl * (m * (n + 1) ^ 3) := by ring
      _ ≤ Ccl * ((m + 1) ^ 2 * (n + 1) ^ 3) :=
        Nat.mul_le_mul_left Ccl (Nat.mul_le_mul_right _ this)
  have h3 : 2 * sC ≤ 50 * ((m + 1) ^ 2 * (n + 1) ^ 3) := by
    have ha : m * (20 * n + 1) + m + 3 ≤ 25 * (m + 1) * (n + 1) := by nlinarith
    have hb : (m + 1) * (n + 1) ≤ (m + 1) ^ 2 * (n + 1) ^ 3 :=
      Nat.mul_le_mul (by nlinarith) hpow3
    have hc : 25 * (m + 1) * (n + 1) ≤ 25 * ((m + 1) ^ 2 * (n + 1) ^ 3) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 25 hb
    omega
  have h5 : sLC ≤ Ccl * ((m + 1) ^ 2 * (n + 1) ^ 3) + 250 * ((m + 1) ^ 2 * (n + 1) ^ 3) + 45 := by
    have hmul : m * (Ccl * (n + 1) ^ 3 + 10 * (m * (20 * n + 1) + m + 3)) =
        m * (Ccl * (n + 1) ^ 3) + 10 * (m * (m * (20 * n + 1) + m + 3)) := by ring
    omega
  have h6 : Ccirc * (Vsz + 1) ^ 2 + (Ccl + 400) * ((m + 1) ^ 2 * (n + 1) ^ 3) ≤
      (Ccirc + 20 * Ccl + 800) * ((Vsz + 1) ^ 2 + (m + 1) ^ 2 * (n + 1) ^ 3) := by
    have ha : Ccirc * (Vsz + 1) ^ 2 ≤ (Ccirc + 20 * Ccl + 800) * (Vsz + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have hb : (Ccl + 400) * ((m + 1) ^ 2 * (n + 1) ^ 3) ≤
        (Ccirc + 20 * Ccl + 800) * ((m + 1) ^ 2 * (n + 1) ^ 3) :=
      Nat.mul_le_mul_right _ (by omega)
    calc Ccirc * (Vsz + 1) ^ 2 + (Ccl + 400) * ((m + 1) ^ 2 * (n + 1) ^ 3)
        ≤ (Ccirc + 20 * Ccl + 800) * (Vsz + 1) ^ 2 +
            (Ccirc + 20 * Ccl + 800) * ((m + 1) ^ 2 * (n + 1) ^ 3) := Nat.add_le_add ha hb
      _ = _ := by ring
  have h7 : Ccl * ((m + 1) ^ 2 * (n + 1) ^ 3) + 250 * ((m + 1) ^ 2 * (n + 1) ^ 3) +
      50 * ((m + 1) ^ 2 * (n + 1) ^ 3) + 100 * ((m + 1) ^ 2 * (n + 1) ^ 3) =
      (Ccl + 400) * ((m + 1) ^ 2 * (n + 1) ^ 3) := by ring
  omega

/-- **Quantitative Reflection-Implies-Simulation for `EF`**: given any `EF` proof of `rfnFormula V`
of symbol size `S`, and any compact CNF `φ` (length `m`, vars `< n`) together with a proof
`π : BitString L` accepted by `V`, `EF` refutes `φ.map Clause.toFormula` in symbol size
`≤ 3 * S + C * ((V.size + 1) ^ 2 + (m + 1) ^ 2 * (n + 1) ^ 3)`. -/
theorem refutableInSize_of_derivableInSize_rfnFormula :
    ∃ C : ℕ, ∀ {n m L S : ℕ} (V : Circuit Boolean.signature (2 * m * n + L) 1)
      (φ : CNF ℕ) (π : BitString L),
      φ.length = m →
      (∀ v ∈ φ.vars, v < n) →
      V.eval Boolean.interpretation (Fin.append (cnfMatrixBits n m φ) π) 0 = true →
      DerivableInSize ([] : List (Formula (RFNVar n m L))) (rfnFormula V) S →
      RefutableInSize (φ.map Clause.toFormula)
        (3 * S + C * ((V.size + 1) ^ 2 + (m + 1) ^ 2 * (n + 1) ^ 3)) := by
  obtain ⟨Ccirc, hCcirc⟩ := exists_frege_andList_subst_circuitExtLines
  obtain ⟨Ccl, hCcl⟩ := exists_frege_clauseSat_of_clause
  refine ⟨Ccirc + 20 * Ccl + 800, fun {n m L S} V φ π hlen hvars hacc hRFN => ?_⟩
  obtain ⟨L_rfn, hL_rfn, hm_rfn, hsz_rfn⟩ := hRFN
  let x : BitString (2 * m * n + L) := Fin.append (cnfMatrixBits n m φ) π
  let traceVal (u : Wire (2 * m * n + L) V.size) : Bool :=
    V.program.trace Boolean.interpretation x u
  let w : Wire (2 * m * n + L) V.size → RFNVar n m L := rfnWire
  let σ : RFNVar n m L → Formula (RFNVar n m L) := fun v =>
    if _hv : v ∈ (rfnFormula V).atoms then
      match v with
      | .pos j i => boolConst (decide ((i.val, true) ∈ φ.getD j.val []))
      | .neg j i => boolConst (decide ((i.val, false) ∈ φ.getD j.val []))
      | .proofBit k => boolConst (π k)
      | .gate g => if hg : g < V.size then boolConst (traceVal (.gate ⟨g, hg⟩)) else var (.gate g)
      | .val i => var (.val i)
      | .ext idx => var (.ext idx)
    else var v
  have hσ_const : ∀ v,
      σ v = var v ∨ (v ∈ (rfnFormula V).atoms ∧ ∃ b : Bool, σ v = boolConst b) := by
    intro v
    by_cases hv : v ∈ (rfnFormula V).atoms
    · cases v with
      | pos j i =>
        exact Or.inr ⟨hv, decide ((i.val, true) ∈ φ.getD j.val []),
          by simp only [σ, hv, ↓reduceDIte]⟩
      | neg j i =>
        exact Or.inr ⟨hv, decide ((i.val, false) ∈ φ.getD j.val []),
          by simp only [σ, hv, ↓reduceDIte]⟩
      | proofBit k =>
        exact Or.inr ⟨hv, π k, by simp only [σ, hv, ↓reduceDIte]⟩
      | gate g =>
        by_cases hg : g < V.size
        · exact Or.inr ⟨hv, traceVal (.gate ⟨g, hg⟩), by simp only [σ, hv, hg, ↓reduceDIte]⟩
        · exact Or.inl (by simp only [σ, hv, hg, ↓reduceDIte])
      | val i => exact Or.inl (by simp only [σ, hv, ↓reduceDIte])
      | ext idx => exact Or.inl (by simp only [σ, hv, ↓reduceDIte])
    · exact Or.inl (by simp only [σ, hv, ↓reduceDIte])
  obtain ⟨hL_sub, hsz_sub⟩ := hL_rfn.subst_const σ hσ_const
  let L₁ : List (Formula ℕ) :=
    (L_rfn.map (Proposition.subst σ)).map (Proposition.subst (var ∘ RFNVar.toNat))
  have hL₁_sz : proofSize L₁ ≤ 3 * S := by
    rw [proofSize_map_var]
    exact hsz_sub.trans (Nat.mul_le_mul_left 3 hsz_rfn)
  have hL₁_pf : IsProof (φ.map Clause.toFormula) ⊥ L₁ := by
    refine ef_weaken_rfn_toNat hL_sub fun γ hγ u hu => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hγ
    have hm : 0 < m := by have := List.length_pos_of_mem hc; omega
    obtain ⟨l, hl, rfl⟩ := mem_vars_of_mem_vars_toFormula hu
    have hu_lt : l.1 < n := hvars l.1 (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl⟩, rfl⟩)
    refine ⟨⟨l.1, hu_lt⟩, rfl, ?_⟩
    rw [mem_atoms_subst_iff]
    refine ⟨.val ⟨l.1, hu_lt⟩, mem_atoms_rfnFormula_val hm ⟨l.1, hu_lt⟩, ?_⟩
    simp only [σ, mem_atoms_rfnFormula_val hm ⟨l.1, hu_lt⟩, ↓reduceDIte, Proposition.atoms,
      List.mem_singleton]
  let τ : RFNVar n m L → Formula ℕ := fun v => (σ v).subst (var ∘ RFNVar.toNat)
  have hcomp_subst : ∀ ψ : Formula (RFNVar n m L),
      (ψ.subst σ).subst (var ∘ RFNVar.toNat) = ψ.subst τ := by
    intro ψ
    induction ψ with
    | atom v => rfl
    | falsum => rfl
    | and A B ihA ihB =>
      change Proposition.and _ _ = Proposition.and _ _; rw [ihA, ihB]
    | or A B ihA ihB =>
      change Proposition.or _ _ = Proposition.or _ _; rw [ihA, ihB]
    | imp A B ihA ihB =>
      change Proposition.imp _ _ = Proposition.imp _ _; rw [ihA, ihB]
  have hrfn_mem : (rfnFormula V).subst τ ∈ L₁ := by
    rw [← hcomp_subst]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm_rfn)
  have hσ_wire : ∀ u : Wire (2 * m * n + L) V.size,
      w u ∈ (rfnFormula V).atoms → σ (w u) = boolConst (traceVal u) := by
    intro u hmem
    cases u with
    | gate k =>
      have hk := k.isLt
      have hmem' : RFNVar.gate k.val ∈ (rfnFormula V).atoms := hmem
      simp only [σ, w, rfnWire, hmem', hk, ↓reduceDIte]
    | input idx =>
      by_cases hlt : idx.val < 2 * m * n
      · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
        have htr : traceVal (.input idx) = cnfMatrixBits n m φ ⟨idx.val, hlt⟩ := by
          simp only [traceVal, Program.trace_input, x]
          convert Fin.append_left (cnfMatrixBits n m φ) π ⟨idx.val, hlt⟩
          exact Fin.ext rfl
        rw [htr]
        have hj_lt : idx.val / 2 / n < m := Nat.div_lt_of_lt_mul (by
          have h2 : 2 * m * n = 2 * (m * n) := by ring
          have hp : idx.val / 2 < m * n := by omega
          rw [Nat.mul_comm n m]; exact hp)
        have hi_lt : idx.val / 2 % n < n := Nat.mod_lt _ hn
        by_cases he : idx.val % 2 = 0
        · have hbe : (idx.val % 2 == 0) = true := beq_iff_eq.2 he
          have hw_eq : w (.input idx) = .pos ⟨idx.val / 2 / n, hj_lt⟩ ⟨idx.val / 2 % n, hi_lt⟩ := by
            simp only [w, rfnWire, hlt, hn, he, ↓reduceDIte, ↓reduceIte]
          rw [hw_eq] at hmem ⊢
          simp only [σ, hmem, ↓reduceDIte, cnfMatrixBits, hbe]
        · have hbe : (idx.val % 2 == 0) = false := beq_false_of_ne he
          have hw_eq : w (.input idx) = .neg ⟨idx.val / 2 / n, hj_lt⟩ ⟨idx.val / 2 % n, hi_lt⟩ := by
            simp only [w, rfnWire, hlt, hn, he, ↓reduceDIte, ↓reduceIte]
          rw [hw_eq] at hmem ⊢
          simp only [σ, hmem, ↓reduceDIte, cnfMatrixBits, hbe]
      · have htr : traceVal (.input idx) =
            π ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩ := by
          simp only [traceVal, Program.trace_input, x]
          convert Fin.append_right (cnfMatrixBits n m φ) π
            ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩
          exact Fin.ext (by dsimp; omega)
        rw [htr]
        have hw_eq : w (.input idx) =
            .proofBit ⟨idx.val - 2 * m * n, by have := idx.isLt; omega⟩ := by
          simp only [w, rfnWire, hlt, ↓reduceDIte]
        rw [hw_eq] at hmem ⊢
        simp only [σ, hmem, ↓reduceDIte]
  have hτ_wire : ∀ u : Wire (2 * m * n + L) V.size,
      w u ∈ (rfnFormula V).atoms → τ (w u) = boolConst (traceVal u) := by
    intro u hmem
    dsimp only [τ]
    rw [hσ_wire u hmem, subst_boolConst]
  let Γ : List (Formula ℕ) := φ.map Clause.toFormula
  let A_f : Formula ℕ := (andList (circuitExtLines w V.program)).subst τ
  let B_f : Formula ℕ := (var (w (V.outputs 0))).subst τ
  let C_f : Formula ℕ := (cnfSatFormula n m L).subst τ
  have hrfn_eq : (rfnFormula V).subst τ = imp A_f (imp B_f (imp C_f ⊥)) := rfl
  have hτ3 : ∀ v, (τ v).size ≤ 3 := fun v => by
    dsimp only [τ]
    rcases hσ_const v with hvar | ⟨-, b, hb⟩
    · rw [hvar]; simp [Proposition.subst, Proposition.size]
    · rw [hb, subst_boolConst]; exact size_boolConst_le b
  have hσ3 : ∀ v, (σ v).size ≤ 3 := fun v => by
    rcases hσ_const v with hvar | ⟨-, b, hb⟩
    · rw [hvar]; simp [Proposition.size]
    · rw [hb]; exact size_boolConst_le b
  have hτ_ext : ∀ u, (∃ χ ∈ circuitExtLines w V.program, w u ∈ χ.atoms) →
      σ (w u) = boolConst (traceVal u) := fun u ⟨χ, hχ, hwu⟩ =>
    hσ_wire u (by
      simp only [rfnFormula, Proposition.atoms, List.mem_append, mem_atoms_andList_iff]
      exact Or.inl ⟨χ, hχ, hwu⟩)
  obtain ⟨LA_r, hLA_r, hmLA_r, hszLA_r⟩ :=
    hCcirc V.program w rfnWire_injective x σ hσ3 hτ_ext ([] : List (Formula (RFNVar n m L)))
  let LA : List (Formula ℕ) := LA_r.map (Proposition.subst (var ∘ RFNVar.toNat))
  have hLA : Frege.IsProof Γ LA :=
    (frege_isProof_subst (var ∘ RFNVar.toNat) hLA_r).mono (List.nil_subset Γ)
  have hmLA : A_f ∈ LA := by
    have hAeq : (andList ((circuitExtLines w V.program).map (Proposition.subst σ))).subst
        (var ∘ RFNVar.toNat) = A_f := by
      rw [subst_andList, List.map_map]
      dsimp only [A_f]
      rw [subst_andList]
      congr 1
      exact List.map_congr_left fun χ _ => hcomp_subst χ
    exact hAeq ▸ List.mem_map_of_mem hmLA_r
  have hszLA : proofSize LA ≤ Ccirc * (V.size + 1) ^ 2 := by
    simpa [LA, proofSize_map_var] using hszLA_r
  have hBeq : B_f = ⊤ := by
    have hmem_out : w (V.outputs 0) ∈ (rfnFormula V).atoms := by
      simp only [rfnFormula, Proposition.atoms, List.mem_append, Proposition.atoms,
        List.mem_singleton]
      exact Or.inr (Or.inl rfl)
    change τ (w (V.outputs 0)) = ⊤
    rw [hτ_wire (V.outputs 0) hmem_out]
    have htr : traceVal (V.outputs 0) = true := hacc
    rw [htr]; rfl
  obtain ⟨LB, hLB, hmLB, hszLB⟩ := frege_top Γ
  rw [← hBeq] at hmLB
  have hC_clause : ∀ ψ ∈ (List.finRange m).map (fun j => (clauseSatFormula j).subst τ),
      ∃ P, Frege.IsProof Γ P ∧ ψ ∈ P ∧ proofSize P ≤ Ccl * (n + 1) ^ 3 := by
    intro ψ hψ
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hψ
    let c : Clause ℕ := φ[j.val]'(hlen ▸ j.isLt)
    have hcΓ : c.toFormula ∈ Γ := List.mem_map.2 ⟨c, List.getElem_mem _, rfl⟩
    have hc_vars : ∀ l ∈ c, l.1 < n := fun l hl =>
      hvars l.1 (List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, List.getElem_mem _, hl⟩, rfl⟩)
    have hgetD : φ.getD j.val [] = c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ j.isLt)]; rfl
    have hmem_v : ∀ i : Fin n, RFNVar.val i ∈ (rfnFormula V).atoms := fun i =>
      mem_atoms_rfnFormula_val (Nat.pos_of_ne_zero fun h0 => by subst h0; exact j.elim0) i
    exact hCcl j c Γ τ hcΓ hc_vars
      (fun i => by
        simp only [τ, σ, mem_atoms_rfnFormula_pos j i, ↓reduceDIte, hgetD, subst_boolConst])
      (fun i => by
        simp only [τ, σ, mem_atoms_rfnFormula_neg j i, ↓reduceDIte, hgetD, subst_boolConst])
      (fun i => by
        simp only [τ, σ, hmem_v i, ↓reduceDIte]; rfl)
  obtain ⟨LC, hLC, hmLC, hszLC⟩ := frege_andList_of_forall _ (Ccl * (n + 1) ^ 3) hC_clause
  have hCeq : andList ((List.finRange m).map (fun j => (clauseSatFormula j).subst τ)) = C_f := by
    simp only [C_f, cnfSatFormula, subst_andList, List.map_map, Function.comp_def]
  rw [hCeq] at hmLC
  let M_all : List (Formula ℕ) := LC ++ (LB ++ LA)
  have hM_all : Frege.IsProof (Γ ++ []) M_all := by
    rw [List.append_nil]; exact (hLA.append hLB).append hLC
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ := EF.IsProof.cut_frege hM_all hL₁_pf (by simp)
  have hm_rfn' : imp A_f (imp B_f (imp C_f ⊥)) ∈ M' ++ L₁ :=
    List.mem_append_right _ (hrfn_eq ▸ hrfn_mem)
  have hm_A' : A_f ∈ M' ++ L₁ :=
    hM'_mem A_f (List.mem_append_right _ (List.mem_append_right _ hmLA))
  have hm_B' : B_f ∈ M' ++ L₁ :=
    hM'_mem B_f (List.mem_append_right _ (List.mem_append_left _ hmLB))
  have hm_C' : C_f ∈ M' ++ L₁ := hM'_mem C_f (List.mem_append_left _ hmLC)
  have hmp1 := hM'.mp hm_A' hm_rfn'
  have hmp2 := hmp1.mp (List.mem_cons_of_mem _ hm_B') List.mem_cons_self
  have hmp3 := hmp2.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm_C')) List.mem_cons_self
  refine ⟨_, hmp3, List.mem_cons_self, ?_⟩
  have hsz_B : B_f.size = 3 := by rw [hBeq]; rfl
  have hsz_C_items := size_subst_clauseSat_items_le τ hτ3
  have hsz_C : C_f.size ≤ m * (20 * n + 1) + m + 3 := by
    rw [← hCeq]
    have h1 := size_andList_le ((List.finRange m).map (fun j => (clauseSatFormula j).subst τ))
    simp only [List.length_map, List.length_finRange] at h1
    omega
  have hsz_LC' : proofSize LC ≤
      m * (Ccl * (n + 1) ^ 3 + 10 * (m * (20 * n + 1) + m + 3)) + 45 := by
    simp only [List.length_map, List.length_finRange] at hszLC
    have hmono : m * (Ccl * (n + 1) ^ 3 +
          10 * (proofSize ((List.finRange m).map (fun j => (clauseSatFormula j).subst τ)) +
            m + 3)) ≤
        m * (Ccl * (n + 1) ^ 3 + 10 * (m * (20 * n + 1) + m + 3)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hsz_M' : proofSize M' ≤ proofSize LA + proofSize LB + proofSize LC := by
    calc proofSize M' ≤ proofSize M_all := hM'_sz
      _ = proofSize LC + (proofSize LB + proofSize LA) := by
          simp [M_all, proofSize_append]
      _ = proofSize LA + proofSize LB + proofSize LC := by ring
  have hfin_eq : proofSize (⊥ :: imp C_f ⊥ :: imp B_f (imp C_f ⊥) :: (M' ++ L₁)) =
      1 + (C_f.size + 2) + (3 + (C_f.size + 2) + 1) + proofSize M' + proofSize L₁ := by
    simp only [proofSize_cons, proofSize_append, Proposition.size, Bot.bot, hsz_B]
    ring
  rw [hfin_eq]
  exact rfn_refute_arith hL₁_sz hsz_M' hszLA hszLB hsz_C hsz_LC'

/-- **Cook (1975) / Krajíček–Pudlák (1989) Non-Uniform Reflection-Implies-Simulation Theorem for
`EF`**: for **every** Cook–Reckhow proof system `P : ProofSystem encCNF UNSAT` and **every** sound
polynomial-size verifier circuit family `V : VerifierCircuitFamily P` (which unconditionally exists
via `exists_verifierCircuitFamily_of_proofSystem`), if `EF` admits polynomial-size proofs of the
reflection principles `rfnFormula (V.circuit n m L)`, then `EF.proofSystem` non-uniformly simulates
`P` (`EF.proofSystem.Simulates P`, i.e., existence of polynomial-size `EF` proofs, as distinct from
Cook's uniform `PSimulates` from `PV`-provable soundness). -/
theorem proofSystem_simulates_of_hasPolyReflection {P : ProofSystem encCNF UNSAT}
    (V : VerifierCircuitFamily P) (hRefl : HasPolyReflection V) :
    EF.proofSystem.Simulates P := by
  obtain ⟨C, hC⟩ := refutableInSize_of_derivableInSize_rfnFormula
  obtain ⟨pRefl, hpRefl⟩ := hRefl
  obtain ⟨cP, dP, hPlen⟩ := P.computable.polyBounded_length.exists_le
  -- Bound `(encCNF (P π)).length ≤ cP * (π.length + 1) ^ dP`
  let qLen : Polynomial ℕ := .C cP * (.X + 1) ^ dP
  let qBase : Polynomial ℕ := 2 * qLen + .X
  let qW : Polynomial ℕ := V.witnessPoly.comp qBase
  let qArg : Polynomial ℕ := 2 * qLen + qW
  let qV : Polynomial ℕ := V.sizePoly.comp qArg
  let qR : Polynomial ℕ := pRefl.comp qArg
  let qEF : Polynomial ℕ :=
    3 * qR + .C C * ((qV + 1) ^ 2 + (qLen + 1) ^ 2 * (qLen + 1) ^ 3)
  let qOut : Polynomial ℕ :=
    2 * qLen + 1 + (4 * (qLen + qEF + 1) + 15) * qEF
  refine ⟨qOut, fun π => ?_⟩
  let φ : CNF ℕ := P π
  let Lπ : ℕ := π.length
  let n : ℕ := φ.vars.length
  let m : ℕ := φ.length
  have hEncBound : (encCNF φ).length ≤ qLen.eval Lπ := by
    have h := hPlen π
    simpa [qLen, φ, Lπ, encBits_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h
  have hm_le : m ≤ (encCNF φ).length := length_le_length_encList _ φ
  have hn_le : n ≤ (encCNF φ).length := SAT.length_vars_le φ
  have hbase_le : n + m + Lπ ≤ qBase.eval Lπ := by
    simp only [qBase, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X]
    omega
  obtain ⟨Lw, w, hLw_le, hacc⟩ := V.complete n m π (CNF.length_compact φ)
    (fun v hv => CNF.mem_vars_compact_lt φ hv)
  have hLw_qW : Lw ≤ qW.eval Lπ := by
    refine hLw_le.trans ?_
    rw [show qW.eval Lπ = V.witnessPoly.eval (qBase.eval Lπ) by simp [qW, Polynomial.eval_comp]]
    exact V.witnessPoly.eval_mono hbase_le
  have harg_le : n + m + Lw ≤ qArg.eval Lπ := by
    simp only [qArg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  have hRefComp : RefutableInSize (φ.compact.map Clause.toFormula)
      (3 * pRefl.eval (n + m + Lw) + C * (((V.circuit n m Lw).size + 1) ^ 2 +
        (m + 1) ^ 2 * (n + 1) ^ 3)) :=
    hC (V.circuit n m Lw) φ.compact w (CNF.length_compact φ)
      (fun v hv => CNF.mem_vars_compact_lt φ hv) hacc (hpRefl n m Lw)
  have hRefOrig := hRefComp.of_compact
  have hS_le : 3 * pRefl.eval (n + m + Lw) + C * (((V.circuit n m Lw).size + 1) ^ 2 +
      (m + 1) ^ 2 * (n + 1) ^ 3) ≤ qEF.eval Lπ := by
    have hR : pRefl.eval (n + m + Lw) ≤ qR.eval Lπ := by
      rw [show qR.eval Lπ = pRefl.eval (qArg.eval Lπ) by simp [qR, Polynomial.eval_comp]]
      exact pRefl.eval_mono harg_le
    have hV : (V.circuit n m Lw).size ≤ qV.eval Lπ := by
      refine (V.size_le n m Lw).trans ?_
      rw [show qV.eval Lπ = V.sizePoly.eval (qArg.eval Lπ) by simp [qV, Polynomial.eval_comp]]
      exact V.sizePoly.eval_mono harg_le
    have hm' : m ≤ qLen.eval Lπ := hm_le.trans hEncBound
    have hn' : n ≤ qLen.eval Lπ := hn_le.trans hEncBound
    simp only [qEF, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one]
    have hsq : ((V.circuit n m Lw).size + 1) ^ 2 ≤ (qV.eval Lπ + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hmn : (m + 1) ^ 2 * (n + 1) ^ 3 ≤ (qLen.eval Lπ + 1) ^ 2 * (qLen.eval Lπ + 1) ^ 3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 3)
    exact Nat.add_le_add (Nat.mul_le_mul_left 3 hR)
      (Nat.mul_le_mul_left C (Nat.add_le_add hsq hmn))
  obtain ⟨πEF, hπEF_eq, hπEF_len⟩ := EF.exists_proofSystem_of_refutableInSize (hRefOrig.mono hS_le)
  refine ⟨πEF, hπEF_eq, hπEF_len.trans ?_⟩
  simp only [qOut, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  have hmul : (4 * ((encCNF φ).length + qEF.eval Lπ + 1) + 15) * qEF.eval Lπ ≤
      (4 * (qLen.eval Lπ + qEF.eval Lπ + 1) + 15) * qEF.eval Lπ :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [Lπ] at hEncBound hmul ⊢
  omega

/-- **Optimality of `EF` from reflection for all proof systems**: if `EF` has polynomial-size
proofs of reflection for every `P : ProofSystem encCNF UNSAT` (with respect to some
`VerifierCircuitFamily P`), then `EF.proofSystem` is an optimal Cook–Reckhow proof system for
`UNSAT`. -/
theorem proofSystem_isOptimal_of_forall_hasPolyReflection
    (h : ∀ P : ProofSystem encCNF UNSAT, ∃ V : VerifierCircuitFamily P, HasPolyReflection V) :
    EF.proofSystem.IsOptimal :=
  fun P => let ⟨V, hV⟩ := h P; proofSystem_simulates_of_hasPolyReflection V hV

/-! ### Part 3: Propositional Consistency `conFormula` and Linear-Size `RFN → CON` -/

/-- **Propositional consistency principle `conFormula V`** (`CON(V)`, specializing `rfnFormula` to
the empty CNF `m = 0`): asserts that no truth assignment satisfies `V`'s circuit wire extensions
while making `V`'s output wire `true` on the trivially satisfiable empty CNF `[]`. -/
@[expose] def conFormula {n L : ℕ} (V : Circuit Boolean.signature (2 * 0 * n + L) 1) :
    Formula (RFNVar n 0 L) :=
  imp (andList (circuitExtLines (rfnWire (n := n) (m := 0) (L := L) (g := V.size)) V.program))
    (imp (var (rfnWire (n := n) (m := 0) (L := L) (g := V.size) (V.outputs 0))) ⊥)

/-- `conFormula V` is a propositional tautology whenever `V` is sound at `m = 0`. -/
theorem eval_conFormula_eq_true {n L : ℕ} {V : Circuit Boolean.signature (2 * 0 * n + L) 1}
    (hV : IsSoundVerifierCircuit n 0 L V) (σ : RFNVar n 0 L → Bool) :
    (conFormula V).eval σ = true := by
  have h := eval_rfnFormula_eq_true hV σ
  simp only [rfnFormula, conFormula, cnfSatFormula, List.finRange_zero, List.map_nil, andList,
    Top.top, Proposition.verum, Proposition.eval_imp_bool, Proposition.eval_bot_bool] at h ⊢
  simpa using h

/-- **Linear-size `EF` reduction `RFN(V) → CON(V)`**: any `EF` proof of `rfnFormula V` at `m = 0`
of symbol size `S` immediately yields an `EF` proof of `conFormula V` of symbol size
`≤ S + C * (V.size + 1)`. -/
theorem derivableInSize_conFormula_of_rfnFormula :
    ∃ C : ℕ, ∀ {n L S : ℕ} (V : Circuit Boolean.signature (2 * 0 * n + L) 1),
      DerivableInSize ([] : List (Formula (RFNVar n 0 L))) (rfnFormula V) S →
      DerivableInSize ([] : List (Formula (RFNVar n 0 L))) (conFormula V)
        (S + C * (V.size + 1)) := by
  obtain ⟨Cs, hCs⟩ := frege_schema_size (k := 2)
    (imp (imp (var 0) (imp (var 1) (imp ⊤ ⊥))) (imp (var 0) (imp (var 1) ⊥)))
    (fun σ => by
      simp only [Top.top, Proposition.verum, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  refine ⟨20 * Cs + 400, fun {n L S} V hRFN => ?_⟩
  obtain ⟨L_rfn, hL_rfn, hm_rfn, hsz_rfn⟩ := hRFN
  have hvars_eq : (conFormula V).atoms = (rfnFormula V).atoms := by
    simp [conFormula, rfnFormula, cnfSatFormula, andList, Proposition.atoms]
  have hL_con : IsProof ([] : List (Formula (RFNVar n 0 L))) (conFormula V) L_rfn := by
    clear hm_rfn hsz_rfn
    induction hL_rfn with
    | nil => exact .nil
    | hyp _ hψ _ => cases hψ
    | ax _ hax ih => exact ih.ax hax
    | mp _ h₁ h₂ ih => exact ih.mp h₁ h₂
    | ext _ hvψ hvΓ hvφ hvL ih => exact ih.ext hvψ hvΓ (hvars_eq ▸ hvφ) hvL
  let A := andList (circuitExtLines (rfnWire (n := n) (m := 0) (L := L) (g := V.size)) V.program)
  let B := var (rfnWire (n := n) (m := 0) (L := L) (g := V.size) (V.outputs 0))
  have hAsz : A.size ≤ 12 * V.size + 3 := by
    have h1 := size_andList_le
      (circuitExtLines (rfnWire (n := n) (m := 0) (L := L) (g := V.size)) V.program)
    have h2 := proofSize_circuitExtLines_le
      (rfnWire (n := n) (m := 0) (L := L) (g := V.size)) V.program
    rw [length_circuitExtLines] at h1
    change (andList _).size ≤ 12 * V.size + 3
    omega
  have hBsz : B.size = 1 := rfl
  obtain ⟨M, hM, hmM, hszM⟩ := hCs [] ![A, B] (12 * V.size + 3) (fun i => by
    fin_cases i
    · exact hAsz
    · simp [hBsz])
  have hmM' : imp (rfnFormula V) (conFormula V) ∈ M := hmM
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Δ := []) (by simpa using hM) hL_con (by simp)
  have hfinal := hM'.mp (List.mem_append_right _ hm_rfn) (hM'_mem _ hmM')
  refine ⟨_, hfinal, List.mem_cons_self, ?_⟩
  have hcon_sz : (conFormula V).size ≤ 12 * V.size + 7 := by
    change (imp A (imp B ⊥)).size ≤ 12 * V.size + 7
    simp only [Proposition.size, hBsz]
    dsimp only [A] at hAsz ⊢
    omega
  have hmax : max 1 (12 * V.size + 3) = 12 * V.size + 3 := by omega
  rw [hmax] at hszM
  have hMle : proofSize M' ≤ 12 * Cs * V.size + 3 * Cs := by
    have h1 : Cs * (12 * V.size + 3) = 12 * Cs * V.size + 3 * Cs := by ring
    omega
  have hbound : 12 * Cs * V.size + 3 * Cs + (12 * V.size + 7) ≤ (20 * Cs + 400) * (V.size + 1) := by
    have h1 : (20 * Cs + 400) * (V.size + 1) =
        20 * Cs * V.size + 20 * Cs + 400 * V.size + 400 := by ring
    have h2 : 12 * Cs * V.size ≤ 20 * Cs * V.size := Nat.mul_le_mul_right V.size (by omega)
    omega
  simp only [proofSize_cons, proofSize_append]
  omega

/-! ### Part 4: Explicit Polynomial-Size `EF` Proofs of `RFN(Resolution)` and Simulation -/

/-! #### General `Frege` combinators for `andList`, `orList`, and symbol-size cut -/

private theorem frege_cut_symbolSize {V : Type*} {Γ Δ M L : List (Formula V)}
    (hM : Frege.IsProof (Γ ++ Δ) M) (hL : Frege.IsProof Γ L) (hΔ : ∀ δ ∈ Δ, δ ∈ L) :
    ∃ M', Frege.IsProof Γ (M' ++ L) ∧ proofSize M' ≤ proofSize M ∧ ∀ φ ∈ M, φ ∈ M' ++ L := by
  obtain ⟨M', hM', hmem, hsub, -, -⟩ := (Frege.isProof_iff_lineProof.1 hM).comp
    (Frege.isProof_iff_lineProof.1 hL) fun x hx => (List.mem_append.1 hx).imp_right (hΔ x)
  exact ⟨M', Frege.isProof_iff_lineProof.2 hM',
    List.Sublist.sum_le_sum (hsub.map Proposition.size) fun _ _ => Nat.zero_le _, hmem⟩

/-- Polarity-generic list-connective projection/injection in `Frege`: derives
`andList xs → a` (`isOr = false`) or `a → orList xs` (`isOr = true`) for any `a ∈ xs` in
`O(|xs| · (fold xs).size)` symbols. -/
private theorem exists_frege_listConnective_mem (isOr : Bool) :
    ∃ C : ℕ, ∀ {V : Type*} (Γ xs : List (Formula V)) {a : Formula V}, a ∈ xs →
      let fold : List (Formula V) → Formula V := match isOr with | true => orList | false => andList
      let goal : Formula V := match isOr with | true => imp a (fold xs) | false => imp (fold xs) a
      ∃ L, Frege.IsProof Γ L ∧ goal ∈ L ∧
        proofSize L ≤ C * (xs.length + 1) * ((fold xs).size + 1) := by
  obtain ⟨Ctr, hCtr⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (var 1)) (imp (imp (var 1) (var 2)) (imp (var 0) (var 2))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  refine ⟨Ctr + 20, fun {V} Γ xs => ?_⟩
  let fold : List (Formula V) → Formula V := match isOr with | true => orList | false => andList
  let goal : List (Formula V) → Formula V → Formula V :=
    fun ys a => match isOr with | true => imp a (fold ys) | false => imp (fold ys) a
  have hchain : ∀ {X Y Z : Formula V} {L₁ L₂ : List (Formula V)} {M : ℕ},
      X.size ≤ M → Y.size ≤ M → Z.size ≤ M →
      Frege.IsProof Γ L₁ → imp X Y ∈ L₁ →
      Frege.IsProof Γ L₂ → imp Y Z ∈ L₂ →
      ∃ L, Frege.IsProof Γ L ∧ imp X Z ∈ L ∧
        proofSize L ≤ proofSize L₁ + proofSize L₂ + Ctr * (M + 1) + 10 * (M + 1) := by
    intro X Y Z L₁ L₂ M hX hY hZ hL₁ hm₁ hL₂ hm₂
    obtain ⟨L₃, hL₃, hm₃, hsz₃⟩ := hCtr Γ ![X, Y, Z] M (fun i => by fin_cases i <;> assumption)
    have hm₃' : imp (imp X Y) (imp (imp Y Z) (imp X Z)) ∈ L₃ := hm₃
    let base := L₃ ++ (L₂ ++ L₁)
    have hbase : Frege.IsProof Γ base := (hL₁.append hL₂).append hL₃
    have hp1 := hbase.mp (List.mem_append_right _ (List.mem_append_right _ hm₁))
      (List.mem_append_left _ hm₃')
    have hp2 := hp1.mp
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hm₂)))
      List.mem_cons_self
    refine ⟨_, hp2, List.mem_cons_self, ?_⟩
    have hL3' : proofSize L₃ ≤ Ctr * (M + 1) :=
      hsz₃.trans (Nat.mul_le_mul_left _ (by omega))
    simp only [proofSize_cons, base, proofSize_append, Proposition.size]
    omega
  induction xs with
  | nil => intro _ ha; cases ha
  | cons φ xs ih =>
    intro a ha
    have hsz_tl : (fold xs).size ≤ (fold (φ :: xs)).size := by
      cases isOr
      · simp only [fold, andList, Proposition.size]; omega
      · simp only [fold, orList, Proposition.size]; omega
    rcases List.mem_cons.1 ha with rfl | ha'
    · have hax : Frege.IsAxiom (goal (a :: xs) a) := by
        cases isOr
        · exact Frege.IsAxiom.andElimL a (andList xs)
        · exact Frege.IsAxiom.orIntroL a (orList xs)
      refine ⟨[goal (a :: xs) a], Frege.IsProof.nil.ax hax, List.mem_cons_self, ?_⟩
      have h1 : a.size ≤ (fold (a :: xs)).size := by
        cases isOr
        · simp only [fold, andList, Proposition.size]; omega
        · simp only [fold, orList, Proposition.size]; omega
      have hgoal_sz : (goal (a :: xs) a).size ≤ 2 * (fold (a :: xs)).size + 1 := by
        cases isOr <;> (simp only [goal, Proposition.size]; omega)
      change proofSize [goal (a :: xs) a] ≤
        (Ctr + 20) * ((a :: xs).length + 1) * ((fold (a :: xs)).size + 1)
      simp only [proofSize_cons, proofSize_nil, List.length_cons]
      have h2 : 2 ≤ (Ctr + 20) * (xs.length + 1 + 1) := by nlinarith
      have h3 := Nat.mul_le_mul_right ((fold (a :: xs)).size + 1) h2
      omega
    · obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := ih ha'
      have hsz₂' : proofSize L₂ ≤ (Ctr + 20) * (xs.length + 1) * ((fold xs).size + 1) := hsz₂
      have hsz_a : a.size ≤ (fold xs).size := by
        cases isOr
        · exact size_le_andList ha'
        · exact size_le_orList ha'
      have hstep : ∃ L, Frege.IsProof Γ L ∧ goal (φ :: xs) a ∈ L ∧
          proofSize L ≤ proofSize L₂ + Ctr * ((fold (φ :: xs)).size + 1) +
            13 * ((fold (φ :: xs)).size + 1) := by
        cases isOr
        · have hax : Frege.IsProof Γ [imp (andList (φ :: xs)) (andList xs)] :=
            Frege.IsProof.nil.ax (Frege.IsAxiom.andElimR φ (andList xs))
          obtain ⟨L, hL, hm, hsz⟩ := hchain le_rfl hsz_tl (hsz_a.trans hsz_tl)
            hax List.mem_cons_self hL₂ hm₂
          refine ⟨L, hL, hm, hsz.trans ?_⟩
          simp only [proofSize_cons, proofSize_nil, Proposition.size, fold] at hsz_tl ⊢
          omega
        · have hax : Frege.IsProof Γ [imp (orList xs) (orList (φ :: xs))] :=
            Frege.IsProof.nil.ax (Frege.IsAxiom.orIntroR φ (orList xs))
          obtain ⟨L, hL, hm, hsz⟩ := hchain (hsz_a.trans hsz_tl) hsz_tl le_rfl
            hL₂ hm₂ hax List.mem_cons_self
          refine ⟨L, hL, hm, hsz.trans ?_⟩
          simp only [proofSize_cons, proofSize_nil, Proposition.size, fold] at hsz_tl ⊢
          omega
      obtain ⟨L, hL, hm, hsz⟩ := hstep
      refine ⟨L, hL, hm, ?_⟩
      change proofSize L ≤ (Ctr + 20) * ((φ :: xs).length + 1) * ((fold (φ :: xs)).size + 1)
      have hL2' : proofSize L₂ ≤ (Ctr + 20) * (xs.length + 1) * ((fold (φ :: xs)).size + 1) :=
        hsz₂'.trans (Nat.mul_le_mul_left _ (by omega))
      simp only [List.length_cons]
      have hadd : (Ctr + 20) * (xs.length + 1 + 1) * ((fold (φ :: xs)).size + 1) =
          (Ctr + 20) * (xs.length + 1) * ((fold (φ :: xs)).size + 1) +
            Ctr * ((fold (φ :: xs)).size + 1) + 20 * ((fold (φ :: xs)).size + 1) := by ring
      omega

/-- From `andList xs`, derive any member `a ∈ xs` in `O(|xs| · (andList xs).size)` `Frege`
symbols. -/
private theorem exists_frege_andList_elim :
    ∃ C : ℕ, ∀ {V : Type*} (Γ xs : List (Formula V)) {a : Formula V}, a ∈ xs →
      ∃ L, Frege.IsProof Γ L ∧ imp (andList xs) a ∈ L ∧
        proofSize L ≤ C * (xs.length + 1) * ((andList xs).size + 1) :=
  exists_frege_listConnective_mem false

/-- Derive `a → orList xs` for any `a ∈ xs` in `O(|xs| · (orList xs).size)` `Frege` symbols. -/
private theorem exists_frege_orList_intro :
    ∃ C : ℕ, ∀ {V : Type*} (Γ xs : List (Formula V)) {a : Formula V}, a ∈ xs →
      ∃ L, Frege.IsProof Γ L ∧ imp a (orList xs) ∈ L ∧
        proofSize L ≤ C * (xs.length + 1) * ((orList xs).size + 1) :=
  exists_frege_listConnective_mem true

/-- Derive `⊥ → T` in closed `Frege` of symbol size `≤ 20 * (T.size + 3)`. -/
private theorem frege_efq {V : Type*} (Γ : List (Formula V)) (T : Formula V) :
    ∃ L, Frege.IsProof Γ L ∧ imp ⊥ T ∈ L ∧ proofSize L ≤ 20 * (T.size + 3) := by
  have h1 : Frege.IsProof Γ [imp ⊥ (Proposition.neg (Proposition.neg T))] :=
    Frege.IsProof.nil.ax (Frege.IsAxiom.k ⊥ (Proposition.neg T))
  have h2 := h1.ax (Frege.IsAxiom.dne T)
  have h3 := h2.ax (Frege.IsAxiom.k (imp (Proposition.neg (Proposition.neg T)) T) ⊥)
  have h4 := h3.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h5 := h4.ax (Frege.IsAxiom.s ⊥ (Proposition.neg (Proposition.neg T)) T)
  have h6 := h5.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have h7 := h6.mp
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    List.mem_cons_self
  refine ⟨_, h7, List.mem_cons_self, ?_⟩
  simp only [proofSize_cons, proofSize_nil, Proposition.size, Proposition.neg, Bot.bot]
  omega

/-- Disjunction elimination over `orList xs` in `Frege` with explicit symbol-size bound. -/
private theorem frege_orList_elim_of_forall {V : Type*} {Γ : List (Formula V)} {T : Formula V}
    (xs : List (Formula V)) (M : ℕ)
    (h : ∀ x ∈ xs, ∃ L, Frege.IsProof Γ L ∧ imp x T ∈ L ∧ proofSize L ≤ M) :
    ∃ L, Frege.IsProof Γ L ∧ imp (orList xs) T ∈ L ∧
      proofSize L ≤ xs.length * (M + 10 * ((orList xs).size + T.size + 3)) +
        20 * (T.size + 3) := by
  induction xs with
  | nil =>
    obtain ⟨L, hL, hm, hsz⟩ := frege_efq Γ T
    exact ⟨L, hL, hm, by simpa using hsz⟩
  | cons x ys ih =>
    obtain ⟨L₁, hL₁, hm₁, hsz₁⟩ := h x List.mem_cons_self
    obtain ⟨L₂, hL₂, hm₂, hsz₂⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    let base := L₂ ++ L₁
    have hbase : Frege.IsProof Γ base := hL₁.append hL₂
    have hax := hbase.ax (Frege.IsAxiom.orElim x (orList ys) T)
    have h1 := hax.mp (List.mem_cons_of_mem _ (List.mem_append_right _ hm₁)) List.mem_cons_self
    have h2 := h1.mp
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm₂)))
      List.mem_cons_self
    refine ⟨_, h2, List.mem_cons_self, ?_⟩
    have hstep : proofSize (imp (orList (x :: ys)) T ::
        imp (imp (orList ys) T) (imp (orList (x :: ys)) T) ::
        imp (imp x T) (imp (imp (orList ys) T) (imp (orList (x :: ys)) T)) :: base) ≤
        proofSize L₁ + proofSize L₂ + 10 * ((orList (x :: ys)).size + T.size + 3) := by
      simp only [proofSize_cons, base, proofSize_append, orList, Proposition.size]
      omega
    have hmono : ys.length * (M + 10 * ((orList ys).size + T.size + 3)) ≤
        ys.length * (M + 10 * ((orList (x :: ys)).size + T.size + 3)) := by
      refine Nat.mul_le_mul_left _ ?_
      simp only [orList, Proposition.size]; omega
    simp only [List.length_cons]
    calc proofSize _
        ≤ proofSize L₁ + proofSize L₂ + 10 * ((orList (x :: ys)).size + T.size + 3) := hstep
      _ ≤ M + (ys.length * (M + 10 * ((orList ys).size + T.size + 3)) + 20 * (T.size + 3)) +
            10 * ((orList (x :: ys)).size + T.size + 3) := by omega
      _ ≤ (ys.length + 1) * (M + 10 * ((orList (x :: ys)).size + T.size + 3)) +
            20 * (T.size + 3) := by
          rw [Nat.add_mul, one_mul]; omega

/-! #### Resolution reflection principle `rfnResolution` and tautology proof -/

/-- Variable namespace for the explicit propositional reflection principle `rfnResolution` on
`s`-line Resolution proofs of `m`-clause CNFs over `n` variables, with `2 + s` extension
atoms (`extValid`, `extSat`, `extLine t`). -/
inductive ResRFNVar (n m s : ℕ) : Type
  /-- Positive occurrence of variable `i` in initial clause `j`. -/
  | posInit (j : Fin m) (i : Fin n)
  /-- Negative occurrence of variable `i` in initial clause `j`. -/
  | negInit (j : Fin m) (i : Fin n)
  /-- Positive occurrence of variable `i` in proof line `t`. -/
  | posLine (t : Fin s) (i : Fin n)
  /-- Negative occurrence of variable `i` in proof line `t`. -/
  | negLine (t : Fin s) (i : Fin n)
  /-- Truth assignment bit `α(i)`. -/
  | val (i : Fin n)
  /-- Fresh extension atom abbreviating `resProofValidFormula`. -/
  | extValid
  /-- Fresh extension atom abbreviating `resCnfSatFormula`. -/
  | extSat
  /-- Fresh extension atom abbreviating clause satisfaction of proof line `t`. -/
  | extLine (t : Fin s)
  deriving DecidableEq

/-- Canonical injective embedding `ResRFNVar n m s → ℕ` sending `val i` to `i.val`. -/
@[expose] def ResRFNVar.toNat {n m s : ℕ} : ResRFNVar n m s → ℕ
  | .val i => i.val
  | .posInit j i => n + Nat.pair 0 (Nat.pair j.val i.val)
  | .negInit j i => n + Nat.pair 1 (Nat.pair j.val i.val)
  | .posLine t i => n + Nat.pair 2 (Nat.pair t.val i.val)
  | .negLine t i => n + Nat.pair 3 (Nat.pair t.val i.val)
  | .extValid => n + Nat.pair 4 0
  | .extSat => n + Nat.pair 5 0
  | .extLine t => n + Nat.pair 6 t.val

theorem ResRFNVar.toNat_injective {n m s : ℕ} :
    Function.Injective (ResRFNVar.toNat (n := n) (m := m) (s := s)) := by
  intro a b h
  cases a with
  | val i₁ =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; exact congrArg ResRFNVar.val (Fin.ext h)
    | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ | extValid | extSat | extLine _ =>
      simp only [ResRFNVar.toNat] at h; have := i₁.isLt; omega
  | posInit j₁ i₁ =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; have := i₂.isLt; omega
    | posInit j₂ i₂ =>
      simp only [ResRFNVar.toNat] at h
      have h1 : Nat.pair 0 (Nat.pair j₁.val i₁.val) = Nat.pair 0 (Nat.pair j₂.val i₂.val) := by
        omega
      have h2 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h1).2
      exact congrArg₂ ResRFNVar.posInit (Fin.ext h2.1) (Fin.ext h2.2)
    | negInit _ _ | posLine _ _ | negLine _ _ | extValid | extSat | extLine _ =>
      simp only [ResRFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | negInit j₁ i₁ =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; have := i₂.isLt; omega
    | negInit j₂ i₂ =>
      simp only [ResRFNVar.toNat] at h
      have h1 : Nat.pair 1 (Nat.pair j₁.val i₁.val) = Nat.pair 1 (Nat.pair j₂.val i₂.val) := by
        omega
      have h2 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h1).2
      exact congrArg₂ ResRFNVar.negInit (Fin.ext h2.1) (Fin.ext h2.2)
    | posInit _ _ | posLine _ _ | negLine _ _ | extValid | extSat | extLine _ =>
      simp only [ResRFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | posLine t₁ i₁ =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; have := i₂.isLt; omega
    | posLine t₂ i₂ =>
      simp only [ResRFNVar.toNat] at h
      have h1 : Nat.pair 2 (Nat.pair t₁.val i₁.val) = Nat.pair 2 (Nat.pair t₂.val i₂.val) := by
        omega
      have h2 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h1).2
      exact congrArg₂ ResRFNVar.posLine (Fin.ext h2.1) (Fin.ext h2.2)
    | posInit _ _ | negInit _ _ | negLine _ _ | extValid | extSat | extLine _ =>
      simp only [ResRFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | negLine t₁ i₁ =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; have := i₂.isLt; omega
    | negLine t₂ i₂ =>
      simp only [ResRFNVar.toNat] at h
      have h1 : Nat.pair 3 (Nat.pair t₁.val i₁.val) = Nat.pair 3 (Nat.pair t₂.val i₂.val) := by
        omega
      have h2 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h1).2
      exact congrArg₂ ResRFNVar.negLine (Fin.ext h2.1) (Fin.ext h2.2)
    | posInit _ _ | negInit _ _ | posLine _ _ | extValid | extSat | extLine _ =>
      simp only [ResRFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | extValid =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; have := i₂.isLt; omega
    | extValid => rfl
    | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ | extSat | extLine _ =>
      simp only [ResRFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | extSat =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; have := i₂.isLt; omega
    | extSat => rfl
    | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ | extValid | extLine _ =>
      simp only [ResRFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)
  | extLine t₁ =>
    cases b with
    | val i₂ => simp only [ResRFNVar.toNat] at h; have := i₂.isLt; omega
    | extLine t₂ =>
      simp only [ResRFNVar.toNat] at h
      have h1 : Nat.pair 6 t₁.val = Nat.pair 6 t₂.val := by omega
      exact congrArg ResRFNVar.extLine (Fin.ext (Nat.pair_eq_pair.1 h1).2)
    | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ | extValid | extSat =>
      simp only [ResRFNVar.toNat] at h; exact False.elim (natPair_tag_ne (by decide) h)

/-- Clause-satisfaction formula for a bit-encoded clause `(p, q)` under assignment `val`. -/
@[expose] def resClauseSatOf {n m s : ℕ} (p q : Fin n → ResRFNVar n m s) :
    Formula (ResRFNVar n m s) :=
  orList <| (List.finRange n).map fun i =>
    .or (.and (var (p i)) (var (.val i)))
      (.and (var (q i)) (Proposition.neg (var (.val i))))

/-- Conjunction asserting that `val` satisfies all `m` initial clauses. -/
@[expose] def resCnfSatFormula (n m s : ℕ) : Formula (ResRFNVar n m s) :=
  andList <| (List.finRange m).map fun j =>
    resClauseSatOf (.posInit j) (.negInit j)

/-- Propositional assertion that clause `(pC, qC)` subsumes (contains every literal of)
clause `(pA, qA)`. -/
@[expose] def resSameClause {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s) :
    Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    .and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))

/-- Propositional assertion that clause `(pC, qC)` is a sound resolvent of `(pA, qA)` and
`(pB, qB)` on pivot variable `v` (retaining `-v` from `A`, `+v` from `B`, and all non-pivot
literals from `A` and `B`). -/
@[expose] def resIsResolventOf {n m s : ℕ}
    (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n) :
    Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    if i = v then
      .and (imp (var (qA i)) (var (qC i))) (imp (var (pB i)) (var (pC i)))
    else
      .and (.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i))))
        (.and (imp (var (pB i)) (var (pC i))) (imp (var (qB i)) (var (qC i))))

/-- Propositional assertion that proof line `t` contains either an initial clause `j : Fin m` or a
valid resolvent of two earlier lines `a, b < t` on some pivot `v : Fin n` (allowing weakening). -/
@[expose] def resStepValidFormula {n m s : ℕ} (t : Fin s) : Formula (ResRFNVar n m s) :=
  .or
    (orList <| (List.finRange m).map fun j =>
      resSameClause (.posInit j) (.negInit j) (.posLine t) (.negLine t))
    (orList <| (List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v)

/-- Propositional assertion that proof line `t` is the empty clause (all literal bits `false`). -/
@[expose] def resEmptyLineFormula {n m s : ℕ} (t : Fin s) : Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    .and (Proposition.neg (var (.posLine t i))) (Proposition.neg (var (.negLine t i)))

/-- Propositional assertion that lines `0, …, s - 1` form a valid Resolution refutation of the
`m`-clause CNF encoded by `(posInit, negInit)` ending with the empty clause at line `s - 1`. -/
@[expose] def resProofValidFormula (n m s : ℕ) (hs : 0 < s) : Formula (ResRFNVar n m s) :=
  .and (andList <| (List.finRange s).map resStepValidFormula)
    (resEmptyLineFormula ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)

/-- **Explicit propositional reflection principle for Resolution (`RFN(Res)`)**: asserts that no
truth assignment makes `resProofValidFormula n m s hs` and `resCnfSatFormula n m s` simultaneously
`true`. -/
@[expose] def rfnResolution (n m s : ℕ) (hs : 0 < s) : Formula (ResRFNVar n m s) :=
  imp (resProofValidFormula n m s hs) (imp (resCnfSatFormula n m s) ⊥)

/-- `rfnResolution n m s hs` is a propositional tautology for all `n, m` and `s > 0`. -/
theorem eval_rfnResolution_eq_true {n m s : ℕ} (hs : 0 < s) (σ : ResRFNVar n m s → Bool) :
    (rfnResolution n m s hs).eval σ = true := by
  simp only [rfnResolution, Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.or_eq_true,
    Bool.not_eq_true']
  by_cases hVal : (resProofValidFormula n m s hs).eval σ = true
  · right
    by_cases hSat : (resCnfSatFormula n m s).eval σ = true
    · exfalso
      simp only [resProofValidFormula, Proposition.eval_and_bool, Bool.and_eq_true,
        eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange, true_and] at hVal
      obtain ⟨hSteps, hEmpty⟩ := hVal
      simp only [resCnfSatFormula, eval_andList, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and] at hSat
      have hInd : ∀ t : ℕ, (ht : t < s) →
          (resClauseSatOf (.posLine ⟨t, ht⟩) (.negLine ⟨t, ht⟩)).eval σ = true := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          have hst := hSteps _ ⟨⟨t, ht⟩, rfl⟩
          simp only [resStepValidFormula, Proposition.eval_or_bool, Bool.or_eq_true, eval_orList,
            List.any_eq_true, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hst
          rcases hst with ⟨_, ⟨j, rfl⟩, hSame⟩ |
              ⟨_, ⟨a, ⟨b, ⟨v, rfl⟩⟩⟩, hRes⟩
          · have hInit := hSat _ ⟨j, rfl⟩
            simp only [resClauseSatOf, eval_orList, List.any_eq_true, List.mem_map,
              List.mem_finRange, true_and] at hInit ⊢
            obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hInit
            simp only [resSameClause, eval_andList, List.all_eq_true, List.mem_map,
              List.mem_finRange, true_and] at hSame
            have hsi := hSame _ ⟨i, rfl⟩
            refine ⟨_, ⟨i, rfl⟩, ?_⟩
            simp only [Proposition.neg, Proposition.eval_or_bool, Proposition.eval_and_bool,
              Proposition.eval_imp_bool, Proposition.eval_atom_bool,
              Proposition.eval_bot_bool] at hi hsi ⊢
            clear * - hi hsi
            revert hi hsi
            generalize σ (.posInit j i) = pA
            generalize σ (.negInit j i) = qA
            generalize σ (.posLine ⟨t, ht⟩ i) = pC
            generalize σ (.negLine ⟨t, ht⟩ i) = qC
            generalize σ (.val i) = vi
            cases pA <;> cases qA <;> cases pC <;> cases qC <;> cases vi <;> decide
          · have hA := ih a.val a.isLt (a.isLt.trans ht)
            have hB := ih b.val b.isLt (b.isLt.trans ht)
            simp only [resIsResolventOf, eval_andList, List.all_eq_true, List.mem_map,
              List.mem_finRange, true_and] at hRes
            have hstep : ∀ {pS qS : Fin n → ResRFNVar n m s},
                (resClauseSatOf pS qS).eval σ = true →
                (∀ i : Fin n,
                  ((σ (pS i) && σ (.val i)) || (σ (qS i) && !σ (.val i))) = true →
                  ((σ (.posLine ⟨t, ht⟩ i) && σ (.val i)) ||
                    (σ (.negLine ⟨t, ht⟩ i) && !σ (.val i))) = true) →
                (resClauseSatOf (.posLine ⟨t, ht⟩) (.negLine ⟨t, ht⟩)).eval σ = true := by
              intro pS qS hS htr
              simp only [resClauseSatOf, eval_orList, List.any_eq_true, List.mem_map,
                List.mem_finRange, true_and] at hS ⊢
              obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hS
              refine ⟨_, ⟨i, rfl⟩, ?_⟩
              simp only [Proposition.neg, Proposition.eval_or_bool, Proposition.eval_and_bool,
                Proposition.eval_imp_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool,
                Bool.or_false] at hi ⊢
              exact htr i hi
            have hnonpiv : ∀ {pS qS pC qC vi : Bool},
                ((pS && vi) || (qS && !vi)) = true →
                ((!pS || pC) && (!qS || qC)) = true →
                ((pC && vi) || (qC && !vi)) = true := by
              intro pS qS pC qC vi h1 h2
              cases pS <;> cases qS <;> cases pC <;> cases qC <;> cases vi <;>
                first | exact rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
            have hpiv : ∀ {a b : Bool}, a = true → (!a || b) = true → b = true := by
              intro a b h1 h2; cases a <;> cases b <;>
                first | exact rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
            cases hv : σ (.val v)
            · refine hstep hA fun i hi => ?_
              have hri := hRes _ ⟨i, rfl⟩
              by_cases hiv : i = v
              · subst hiv
                simp only [↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
                  Proposition.eval_atom_bool, hv, Bool.and_false, Bool.not_false, Bool.and_true,
                  Bool.false_or, Bool.and_eq_true] at hi hri ⊢
                exact hpiv hi hri.1
              · simp only [hiv, ↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
                  Proposition.eval_atom_bool, Bool.and_eq_true] at hri
                exact hnonpiv hi (Bool.and_eq_true_iff.2 hri.1)
            · refine hstep hB fun i hi => ?_
              have hri := hRes _ ⟨i, rfl⟩
              by_cases hiv : i = v
              · subst hiv
                simp only [↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
                  Proposition.eval_atom_bool, hv, Bool.and_true, Bool.not_true, Bool.and_false,
                  Bool.or_false, Bool.and_eq_true] at hi hri ⊢
                exact hpiv hi hri.2
              · simp only [hiv, ↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
                  Proposition.eval_atom_bool, Bool.and_eq_true] at hri
                exact hnonpiv hi (Bool.and_eq_true_iff.2 hri.2)
      have hLast := hInd (s - 1) (Nat.sub_lt hs Nat.one_pos)
      simp only [resClauseSatOf, eval_orList, List.any_eq_true, List.mem_map, List.mem_finRange,
        true_and] at hLast
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hLast
      simp only [resEmptyLineFormula, eval_andList, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and] at hEmpty
      have hei := hEmpty _ ⟨i, rfl⟩
      simp only [Proposition.neg, Proposition.eval_or_bool, Proposition.eval_and_bool,
        Proposition.eval_imp_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool] at hi hei
      clear * - hi hei
      revert hi hei
      generalize σ (.posLine ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ i) = pL
      generalize σ (.negLine ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ i) = qL
      generalize σ (.val i) = vi
      cases pL <;> cases qL <;> cases vi <;> decide
    · left; exact Bool.eq_false_iff.2 hSat
  · left; exact Bool.eq_false_iff.2 hVal

/-! #### Formula size bounds and transfer lemmas for `RFN(Resolution)` -/

private theorem proofSize_le_mul_length {V : Type*} (xs : List (Formula V)) (B : ℕ)
    (h : ∀ φ ∈ xs, φ.size ≤ B) : proofSize xs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hxs := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [proofSize_cons, List.length_cons, Nat.add_mul, one_mul]; omega

private theorem forall_fin3_le {V : Type*} {a b c : Formula V} {M : ℕ}
    (h0 : a.size ≤ M) (h1 : b.size ≤ M) (h2 : c.size ≤ M) :
    ∀ k : Fin 3, (![a, b, c] k).size ≤ M :=
  fun k => by fin_cases k <;> assumption

private theorem forall_fin4_le {V : Type*} {a b c d : Formula V} {M : ℕ}
    (h0 : a.size ≤ M) (h1 : b.size ≤ M) (h2 : c.size ≤ M) (h3 : d.size ≤ M) :
    ∀ k : Fin 4, (![a, b, c, d] k).size ≤ M :=
  fun k => by fin_cases k <;> assumption

private theorem forall_fin5_le {V : Type*} {a b c d e : Formula V} {M : ℕ}
    (h0 : a.size ≤ M) (h1 : b.size ≤ M) (h2 : c.size ≤ M) (h3 : d.size ≤ M) (h4 : e.size ≤ M) :
    ∀ k : Fin 5, (![a, b, c, d, e] k).size ≤ M :=
  fun k => by fin_cases k <;> assumption

private theorem size_resClauseSatOf_le {n m s : ℕ} (p q : Fin n → ResRFNVar n m s) :
    (resClauseSatOf p q).size ≤ 12 * n + 1 := by
  let xs : List (Formula (ResRFNVar n m s)) := (List.finRange n).map fun i =>
    Proposition.or (Proposition.and (var (p i)) (var (.val i)))
      (Proposition.and (var (q i)) (Proposition.neg (var (.val i))))
  have h1 := size_orList_le xs
  have hss := proofSize_le_mul_length xs 11 fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    simp only [Proposition.size]; omega
  have hlen : xs.length = n := by simp [xs]
  rw [hlen] at h1 hss
  exact h1.trans (by omega)

private theorem size_resCnfSatFormula_le (n m s : ℕ) :
    (resCnfSatFormula n m s).size ≤ 14 * (m + 1) * (n + 1) := by
  let xs : List (Formula (ResRFNVar n m s)) := (List.finRange m).map fun j =>
    resClauseSatOf (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
  have h1 := size_andList_le xs
  have hss := proofSize_le_mul_length xs (12 * n + 1) fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact size_resClauseSatOf_le _ _
  have hlen : xs.length = m := by simp [xs]
  rw [hlen] at h1 hss
  have : m * (12 * n + 1) + m + 3 ≤ 14 * (m + 1) * (n + 1) := by nlinarith
  exact h1.trans (by omega)

private theorem size_resSameClause_le {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s) :
    (resSameClause pA qA pC qC).size ≤ 10 * n + 3 := by
  let xs : List (Formula (ResRFNVar n m s)) := (List.finRange n).map fun i =>
    Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
  have h1 := size_andList_le xs
  have hss := proofSize_le_mul_length xs 9 fun φ hφ => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
    simp only [Proposition.size]; omega
  have hlen : xs.length = n := by simp [xs]
  rw [hlen] at h1 hss
  exact h1.trans (by omega)

private theorem size_andList_le_of_forall {V : Type*} (xs : List (Formula V)) (B : ℕ)
    (h : ∀ φ ∈ xs, φ.size ≤ B) : (andList xs).size ≤ xs.length * (B + 1) + 3 := by
  have h1 := size_andList_le xs
  have h2 := proofSize_le_mul_length xs B h
  have hring : xs.length * B + xs.length = xs.length * (B + 1) := by ring
  omega

private theorem size_orList_le_of_forall {V : Type*} (xs : List (Formula V)) (B : ℕ)
    (h : ∀ φ ∈ xs, φ.size ≤ B) : (orList xs).size ≤ xs.length * (B + 1) + 1 := by
  have h1 := size_orList_le xs
  have h2 := proofSize_le_mul_length xs B h
  have hring : xs.length * B + xs.length = xs.length * (B + 1) := by ring
  omega

private theorem size_resIsResolventOf_le {n m s : ℕ}
    (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n) :
    (resIsResolventOf pA qA pB qB pC qC v).size ≤ 18 * n + 3 := by
  unfold resIsResolventOf
  refine (size_andList_le_of_forall _ 17 fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  split_ifs <;> simp only [Proposition.size] <;> omega

private theorem size_resEmptyLineFormula_le {n m s : ℕ} (t : Fin s) :
    (resEmptyLineFormula (n := n) (m := m) (s := s) t).size ≤ 10 * n + 3 := by
  unfold resEmptyLineFormula
  refine (size_andList_le_of_forall _ 9 fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  simp only [Proposition.size]; omega

private theorem length_resStep_right_le {n m s : ℕ} (t : Fin s) :
    ((List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf (n := n) (m := m) (s := s)
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v).length ≤ s * s * n := by
  refine (List.length_flatMap_le (k := t.val * n) fun a _ => ?_).trans ?_
  · refine (List.length_flatMap_le (k := n) fun b _ => ?_).trans (by simp)
    simp only [List.length_map, List.length_finRange]; exact le_rfl
  · rw [List.length_finRange]
    have ht : t.val ≤ s := Nat.le_of_lt t.isLt
    exact (Nat.mul_le_mul ht (Nat.mul_le_mul_right n ht)).trans (by ring_nf; exact le_rfl)

private theorem size_resStep_left_le {n m s : ℕ} (t : Fin s) :
    (orList ((List.finRange m).map fun j =>
      resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
        (.posLine t) (.negLine t))).size ≤ 15 * (n + m + s + 1) ^ 4 := by
  refine (size_orList_le_of_forall _ (10 * n + 3) fun φ hφ => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ; exact size_resSameClause_le _ _ _ _
  · simp only [List.length_map, List.length_finRange]
    let N := n + m + s + 1
    have h1 : m * n ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    have h2 : m ≤ N ^ 2 :=
      (by dsimp only [N]; omega : m ≤ N).trans (le_pow_of_pos (by dsimp only [N]; omega) (by omega))
    have h3 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by dsimp only [N]; omega)
    have h4 : m * (10 * n + 3 + 1) = 10 * (m * n) + 4 * m := by ring
    have h15 := Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right (by dsimp only [N]; omega : 1 ≤ N)
      (by omega : 2 ≤ 4))
    change _ ≤ 15 * N ^ 4
    omega

private theorem size_resStep_right_le {n m s : ℕ} (t : Fin s) :
    (orList ((List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf (n := n) (m := m) (s := s)
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v)).size ≤ 24 * (n + m + s + 1) ^ 4 := by
  refine (size_orList_le_of_forall _ (18 * n + 3) fun φ hφ => ?_).trans ?_
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hφ
    obtain ⟨a, b, v, rfl⟩ := hφ; exact size_resIsResolventOf_le _ _ _ _ _ _ _
  · have hlen := length_resStep_right_le (n := n) (m := m) (s := s) t
    let N := n + m + s + 1
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
    have h1 : s * s ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    have h2 : n * (18 * n + 4) ≤ 22 * N ^ 2 := by
      have hnn : n * n ≤ N ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
      have hn2 : n ≤ N ^ 2 :=
        (by dsimp only [N]; omega : n ≤ N).trans (le_pow_of_pos hN1 (by omega))
      have heq : n * (18 * n + 4) = 18 * (n * n) + 4 * n := by ring
      omega
    have h3 : (s * s * n) * (18 * n + 4) ≤ 22 * N ^ 4 := by
      calc (s * s * n) * (18 * n + 4) = (s * s) * (n * (18 * n + 4)) := by ring
        _ ≤ N ^ 2 * (22 * N ^ 2) := Nat.mul_le_mul h1 h2
        _ = 22 * N ^ 4 := by ring
    have hmul : _ * (18 * n + 3 + 1) ≤ (s * s * n) * (18 * n + 4) := Nat.mul_le_mul_right _ hlen
    change _ ≤ 24 * N ^ 4
    omega

private theorem size_resStepValidFormula_le {n m s : ℕ} (t : Fin s) :
    (resStepValidFormula (n := n) (m := m) (s := s) t).size ≤ 40 * (n + m + s + 1) ^ 4 := by
  unfold resStepValidFormula
  simp only [Proposition.size]
  have hL := size_resStep_left_le (n := n) (m := m) (s := s) t
  have hR := size_resStep_right_le (n := n) (m := m) (s := s) t
  have h1N4 : 1 ≤ (n + m + s + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

private theorem size_resProofValidFormula_le (n m s : ℕ) (hs : 0 < s) :
    (resProofValidFormula n m s hs).size ≤ 60 * (n + m + s + 1) ^ 5 := by
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let xs := (List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s))
  have hsteps := size_andList_le xs
  have hss := proofSize_le_mul_length xs (40 * N ^ 4) fun φ hφ => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hφ
    exact size_resStepValidFormula_le t
  have hlen : xs.length = s := by simp [xs]
  rw [hlen] at hsteps hss
  have hempty := size_resEmptyLineFormula_le (n := n) (m := m) (s := s)
    ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hmul : s * (40 * N ^ 4) ≤ 40 * N ^ 5 := by
    calc s * (40 * N ^ 4) = 40 * (s * N ^ 4) := by ring
      _ ≤ 40 * (N * N ^ 4) :=
          Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by dsimp only [N]; omega))
      _ = 40 * N ^ 5 := by ring
  have hN5 : N ≤ N ^ 5 := le_pow_of_pos hN1 (by omega)
  change (Proposition.and (andList xs)
    (resEmptyLineFormula ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).size ≤ 60 * N ^ 5
  simp only [Proposition.size]
  have : s + 3 + (10 * n + 3) + 1 ≤ 20 * N := by dsimp only [N]; omega
  omega

private theorem frege_schema_resClause_same :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (f : Fin 5 → Formula V) (M : ℕ),
      (∀ i, (f i).size ≤ M) →
      ∃ L, Frege.IsProof Γ L ∧
        (imp (.and (imp (var 0) (var 2)) (imp (var 1) (var 3)))
          (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
            (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4)))))).subst f ∈ L ∧
        proofSize L ≤ C * max 1 M :=
  frege_schema_size (k := 5) _ (fun σ => by
    simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_or_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)

private theorem frege_res_orList_elim_pow3 {V : Type*} {Γ xs : List (Formula V)} {T : Formula V}
    {C_br n k₁ k₂ : ℕ}
    (hlen : xs.length = n)
    (h10 : 10 * ((orList xs).size + T.size + 3) ≤ k₁ * (n + 1) ^ 2)
    (h20 : 20 * (T.size + 3) ≤ k₂ * (n + 1) ^ 3)
    (hbr : ∀ x ∈ xs, ∃ L, Frege.IsProof Γ L ∧ imp x T ∈ L ∧ proofSize L ≤ C_br * (n + 1) ^ 2) :
    ∃ L, Frege.IsProof Γ L ∧ imp (orList xs) T ∈ L ∧
      proofSize L ≤ (C_br + k₁ + k₂) * (n + 1) ^ 3 := by
  obtain ⟨L, hL, hm, hsz⟩ := frege_orList_elim_of_forall xs (C_br * (n + 1) ^ 2) hbr
  refine ⟨L, hL, hm, hsz.trans ?_⟩
  rw [hlen]
  have hmul : n * (C_br * (n + 1) ^ 2 + 10 * ((orList xs).size + T.size + 3)) ≤
      (C_br + k₁) * (n + 1) ^ 3 := by
    calc _ ≤ (n + 1) * (C_br * (n + 1) ^ 2 + k₁ * (n + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_left h10 _)
      _ = (C_br + k₁) * (n + 1) ^ 3 := by ring
  have hring : (C_br + k₁) * (n + 1) ^ 3 + k₂ * (n + 1) ^ 3 =
      (C_br + k₁ + k₂) * (n + 1) ^ 3 := by ring
  omega

private theorem frege_orList_elim_pow7 {V : Type*} {Γ xs : List (Formula V)} {T : Formula V}
    {C_b N : ℕ} (hN1 : 1 ≤ N) (hlen : xs.length ≤ N ^ 3)
    (hsz : (orList xs).size ≤ 40 * N ^ 4) (hT : T.size ≤ 5)
    (hbr : ∀ x ∈ xs, ∃ L, Frege.IsProof Γ L ∧ imp x T ∈ L ∧ proofSize L ≤ C_b * N ^ 3) :
    ∃ L, Frege.IsProof Γ L ∧ imp (orList xs) T ∈ L ∧ proofSize L ≤ (C_b + 800) * N ^ 7 := by
  obtain ⟨L, hL, hm, hszL⟩ := frege_orList_elim_of_forall xs (C_b * N ^ 3) hbr
  refine ⟨L, hL, hm, hszL.trans ?_⟩
  have hN34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
  have h1N7 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
  have h2 : C_b * N ^ 3 + 10 * ((orList xs).size + T.size + 3) ≤ (C_b + 500) * N ^ 4 := by
    have hca : C_b * N ^ 3 ≤ C_b * N ^ 4 := Nat.mul_le_mul_left C_b hN34
    have hring : C_b * N ^ 4 + 500 * N ^ 4 = (C_b + 500) * N ^ 4 := by ring
    omega
  have h3 : xs.length * (C_b * N ^ 3 + 10 * ((orList xs).size + T.size + 3)) ≤
      (C_b + 500) * N ^ 7 := by
    calc _ ≤ N ^ 3 * ((C_b + 500) * N ^ 4) := Nat.mul_le_mul hlen h2
      _ = (C_b + 500) * N ^ 7 := by ring
  have hring : (C_b + 500) * N ^ 7 + 200 * N ^ 7 ≤ (C_b + 800) * N ^ 7 := by
    calc _ = (C_b + 700) * N ^ 7 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem res_branch3_sq_le {s x₁ x₂ x₃ c₁ c₂ c₃ c₄ C B : ℕ}
    (hs : s ≤ x₁ + x₂ + x₃ + c₄ * B) (h1 : x₁ ≤ c₁ * B) (h2 : x₂ ≤ c₂ * B) (h3 : x₃ ≤ c₃ * B)
    (hc : c₁ + c₂ + c₃ + c₄ ≤ C) : s ≤ C * B := by
  have hring : c₁ * B + c₂ * B + c₃ * B + c₄ * B = (c₁ + c₂ + c₃ + c₄) * B := by ring
  have hC : (c₁ + c₂ + c₃ + c₄) * B ≤ C * B := Nat.mul_le_mul_right B hc
  omega

private theorem exists_frege_resClauseSat_intro :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (p q : Fin n → ResRFNVar n m s) (i : Fin n),
      ∃ L, Frege.IsProof Γ L ∧
        imp (Proposition.or (Proposition.and (var (p i)) (var (.val i)))
          (Proposition.and (var (q i)) (Proposition.neg (var (.val i)))))
          (resClauseSatOf p q) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 2 := by
  obtain ⟨Coi, hCoi⟩ := exists_frege_orList_intro
  refine ⟨14 * Coi, fun {n m s} Γ p q i => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hCoi Γ _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have hszC := size_resClauseSatOf_le p q
  exact ⟨L, hL, hm, scale_mul_sq_coef_le (by simpa using hsz) le_rfl
    (by change (resClauseSatOf p q).size + 1 ≤ _; omega)⟩

private theorem frege_res_orList_elim_flip_pow3 :
    ∃ C : ℕ, ∀ {V : Type*} {Γ xs : List (Formula V)} {H R : Formula V} {C_br n : ℕ},
      xs.length = n → (orList xs).size ≤ 12 * n + 1 → H.size ≤ 10 * n + 3 → R.size ≤ 12 * n + 1 →
      (∀ x ∈ xs, ∃ L, Frege.IsProof Γ L ∧ imp x (imp H R) ∈ L ∧
        proofSize L ≤ C_br * (n + 1) ^ 2) →
      ∃ L, Frege.IsProof Γ L ∧ imp H (imp (orList xs) R) ∈ L ∧
        proofSize L ≤ (C_br + C) * (n + 1) ^ 3 := by
  obtain ⟨Cfl, hCfl⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (imp (var 1) (var 2))) (imp (var 1) (imp (var 0) (var 2))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  refine ⟨15 * Cfl + 1000, fun {V} {Γ xs H R C_br n} hlen hxs hH hR hbr => ?_⟩
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := le_pow_of_pos (by omega) (by omega)
  have hTsz : (imp H R).size ≤ 22 * n + 5 := by simp only [Proposition.size]; omega
  obtain ⟨Lor, hLor, hmOr, hszOr⟩ := frege_res_orList_elim_pow3 (xs := xs) (n := n)
    (k₁ := 400) (k₂ := 500) hlen (by nlinarith) (by omega) hbr
  let Mf := 12 * n + 10
  obtain ⟨Lfl, hLfl, hmFl, hszFl⟩ := hCfl Γ ![orList xs, H, R] Mf
    (forall_fin3_le (by dsimp only [Mf]; omega) (by dsimp only [Mf]; omega)
      (by dsimp only [Mf]; omega))
  have hmFl' : imp (imp (orList xs) (imp H R)) (imp H (imp (orList xs) R)) ∈ Lfl := hmFl
  obtain ⟨L, hL, hm, hsz⟩ := frege_mp hLor hmOr hLfl hmFl'
  refine ⟨L, hL, hm, ?_⟩
  have hFl1 : proofSize Lfl ≤ 15 * Cfl * (n + 1) ^ 3 :=
    scale_mul_le hszFl (Nat.max_le.2 ⟨by omega, by dsimp only [Mf]; omega⟩)
  simp only [Proposition.size] at hsz
  have hring : (C_br + 400 + 500) * (n + 1) ^ 3 + 15 * Cfl * (n + 1) ^ 3 + 100 * (n + 1) ^ 3 =
      (C_br + (15 * Cfl + 1000)) * (n + 1) ^ 3 := by ring
  omega

/-- Clause-subsumption soundness in `Frege`:
`resSameClause pA qA pC qC → resClauseSatOf pA qA → resClauseSatOf pC qC` in `O((n + 1) ^ 3)`
symbols. -/
private theorem exists_frege_resSameClause_transfer :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pC qC : Fin n → ResRFNVar n m s),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resSameClause pA qA pC qC)
          (imp (resClauseSatOf pA qA) (resClauseSatOf pC qC)) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Cae, hCae⟩ := exists_frege_andList_elim
  obtain ⟨Coi, hCoi⟩ := exists_frege_resClauseSat_intro
  obtain ⟨Cs1, hCs1⟩ := frege_schema_resClause_same
  obtain ⟨Cs2, hCs2⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (var 1))
      (imp (imp (var 1) (imp (var 2) (var 3)))
        (imp (imp (var 3) (var 4)) (imp (var 2) (imp (var 0) (var 4))))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Cfl, hCfl⟩ := frege_res_orList_elim_flip_pow3
  let C_branch : ℕ := 30 * (Cae + Coi + Cs1 + Cs2 + 30)
  refine ⟨C_branch + Cfl, fun {n m s} Γ pA qA pC qC => ?_⟩
  let H := resSameClause pA qA pC qC
  let satC := resClauseSatOf pC qC
  have hHsz : H.size ≤ 10 * n + 3 := size_resSameClause_le pA qA pC qC
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  let condItems := (List.finRange n).map fun i =>
    Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
  refine hCfl (by simp) (size_resClauseSatOf_le pA qA) hHsz hCsz fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  let cond_i := Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
  let itemA_i := Proposition.or (Proposition.and (var (pA i)) (var (.val i)))
    (Proposition.and (var (qA i)) (Proposition.neg (var (.val i))))
  let itemC_i := Proposition.or (Proposition.and (var (pC i)) (var (.val i)))
    (Proposition.and (var (qC i)) (Proposition.neg (var (.val i))))
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hCae Γ condItems (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hCoi Γ pC qC i
  obtain ⟨L3, hL3, hm3, hsz3⟩ := hCs1 Γ ![var (pA i), var (qA i), var (pC i), var (qC i),
    var (.val i)] 1 (fun k => by fin_cases k <;> simp [Proposition.size])
  have hm3' : imp cond_i (imp itemA_i itemC_i) ∈ L3 := hm3
  let M := 12 * n + 15
  have hcond_sz : cond_i.size ≤ 10 := by simp only [cond_i, Proposition.size]; omega
  have hia_sz : itemA_i.size ≤ 12 := by simp only [itemA_i, Proposition.size]; omega
  have hic_sz : itemC_i.size ≤ 12 := by simp only [itemC_i, Proposition.size]; omega
  obtain ⟨L4, hL4, hm4, hsz4⟩ := hCs2 Γ ![H, cond_i, itemA_i, itemC_i, satC] M
    (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
      (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
  have hm4' : imp (imp H cond_i)
      (imp (imp cond_i (imp itemA_i itemC_i))
        (imp (imp itemC_i satC) (imp itemA_i (imp H satC)))) ∈ L4 := hm4
  obtain ⟨L, hL, hm, hsz⟩ := frege_mp3 hL1 hm1 hL3 hm3' hL2 hm2 hL4 hm4'
  refine ⟨L, hL, hm, ?_⟩
  have h1 : proofSize L1 ≤ 12 * Cae * (n + 1) ^ 2 :=
    scale_mul_sq_coef_le (by simpa [condItems] using hsz1) le_rfl (by change H.size + 1 ≤ _; omega)
  have h3 : proofSize L3 ≤ Cs1 * (n + 1) ^ 2 :=
    hsz3.trans (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
  have h4 : proofSize L4 ≤ 15 * Cs2 * (n + 1) ^ 2 :=
    scale_mul_le hsz4 (Nat.max_le.2 ⟨by nlinarith, by dsimp only [M]; nlinarith⟩)
  simp only [Proposition.size] at hsz
  have hsum : (12 * Cae + Coi + Cs1 + 15 * Cs2 + 250) * (n + 1) ^ 2 ≤
      C_branch * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [C_branch]; omega)
  have hring : 12 * Cae * (n + 1) ^ 2 + Coi * (n + 1) ^ 2 + Cs1 * (n + 1) ^ 2 +
      15 * Cs2 * (n + 1) ^ 2 + 250 * (n + 1) ^ 2 =
      (12 * Cae + Coi + Cs1 + 15 * Cs2 + 250) * (n + 1) ^ 2 := by ring
  nlinarith

/-- Polarity-generic pivot branch of resolution soundness in `Frege`:
derives `satB → var (.val v) → resIsResolventOf ... → satC` (`pol = true`) or
`satA → ¬var (.val v) → resIsResolventOf ... → satC` (`pol = false`) in `O((n + 1) ^ 3)` symbols. -/
private theorem exists_frege_resIsResolventOf_pol (pol : Bool) :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resClauseSatOf (match pol with | true => pB | false => pA)
              (match pol with | true => qB | false => qA))
          (imp (match pol with | true => var (.val v) | false => Proposition.neg (var (.val v)))
            (imp (resIsResolventOf pA qA pB qB pC qC v) (resClauseSatOf pC qC))) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Cae, hCae⟩ := exists_frege_andList_elim
  obtain ⟨Coi, hCoi⟩ := exists_frege_resClauseSat_intro
  obtain ⟨CpolV, hCpolV⟩ := frege_schema_size (k := 5)
    (match pol with
    | true =>
      imp (imp (var 0) (var 2))
        (imp (var 4)
          (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
            (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4))))))
    | false =>
      imp (imp (var 1) (var 3))
        (imp (Proposition.neg (var 4))
          (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
            (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4)))))))
    (fun σ => by
      cases pol <;>
        simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
          Proposition.eval_or_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool] <;>
        cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Csame, hCsame⟩ := frege_schema_resClause_same
  obtain ⟨CcSide, hCcSide⟩ := frege_schema_size (k := 5)
    (match pol with
    | true =>
      imp (imp (var 0) (.and (var 1) (var 2)))
        (imp (imp (var 2) (imp (var 3) (var 4))) (imp (var 3) (imp (var 0) (var 4))))
    | false =>
      imp (imp (var 0) (.and (var 1) (var 2)))
        (imp (imp (var 1) (imp (var 3) (var 4))) (imp (var 3) (imp (var 0) (var 4)))))
    (fun σ => by
      cases pol <;>
        simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool,
          Proposition.eval_atom_bool] <;>
        cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Clift, hClift⟩ := frege_schema_size (k := 5)
    (imp (imp (var 2) (imp (var 1) (var 3)))
      (imp (imp (var 3) (var 4)) (imp (var 2) (imp (var 0) (imp (var 1) (var 4))))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨CcV, hCcV⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (var 1))
      (imp (imp (var 1) (imp (var 2) (imp (var 3) (var 4))))
        (imp (var 3) (imp (var 2) (imp (var 0) (var 4))))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Clift2, hClift2⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (imp (var 3) (var 4)) (imp (var 0) (imp (var 1) (imp (var 2) (var 4))))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Cproj, hCproj⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (var 1)) (imp (imp (var 1) (var 2)) (imp (var 0) (var 2))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  let C_br : ℕ := 40 * (Cae + Coi + CpolV + Csame + CcSide + Clift + CcV + Clift2 + Cproj + 50)
  refine ⟨C_br + 1500, fun {n m s} Γ pA qA pB qB pC qC v => ?_⟩
  let pS := match pol with | true => pB | false => pA
  let qS := match pol with | true => qB | false => qA
  let pivLit : Formula (ResRFNVar n m s) :=
    match pol with | true => var (.val v) | false => Proposition.neg (var (.val v))
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satS := resClauseSatOf pS qS
  let satC := resClauseSatOf pC qC
  have hHsz : H.size ≤ 18 * n + 3 := size_resIsResolventOf_le pA qA pB qB pC qC v
  have hSsz : satS.size ≤ 12 * n + 1 := size_resClauseSatOf_le pS qS
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  have hpiv_sz : pivLit.size ≤ 3 := by cases pol <;> simp [pivLit, Proposition.size]
  have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := le_pow_of_pos (by omega) (by omega)
  let condItems := (List.finRange n).map fun i =>
    if i = v then
      Proposition.and (imp (var (qA i)) (var (qC i))) (imp (var (pB i)) (var (pC i)))
    else
      Proposition.and
        (Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i))))
        (Proposition.and (imp (var (pB i)) (var (pC i))) (imp (var (qB i)) (var (qC i))))
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := le_pow_of_pos (by omega) (by omega)
  have hT_sz : (imp pivLit (imp H satC)).size ≤ 34 * n + 12 := by
    simp only [Proposition.size]; omega
  obtain ⟨Lpol, hLpol, hmPol, hszPol⟩ := frege_res_orList_elim_pow3
    (xs := (List.finRange n).map fun i =>
      Proposition.or (Proposition.and (var (pS i)) (var (.val i)))
        (Proposition.and (var (qS i)) (Proposition.neg (var (.val i)))))
    (n := n) (C_br := C_br) (k₁ := 600) (k₂ := 900) (by simp)
    (by
      change 10 * (satS.size + (imp pivLit (imp H satC)).size + 3) ≤ _
      exact (by omega : 10 * (satS.size + (imp pivLit (imp H satC)).size + 3) ≤ 600 * (n + 1)).trans
        (Nat.mul_le_mul_left 600 hnsq))
    (by omega) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    let itemS_i := Proposition.or (Proposition.and (var (pS i)) (var (.val i)))
      (Proposition.and (var (qS i)) (Proposition.neg (var (.val i))))
    let itemC_i := Proposition.or (Proposition.and (var (pC i)) (var (.val i)))
      (Proposition.and (var (qC i)) (Proposition.neg (var (.val i))))
    obtain ⟨L2, hL2, hm2, hsz2⟩ := hCoi Γ pC qC i
    have hm2' : imp itemC_i satC ∈ L2 := hm2
    let M := 18 * n + 20
    have hM_le : max 1 M ≤ 20 * (n + 1) ^ 2 :=
      Nat.max_le.2 ⟨by omega, by dsimp only [M]; omega⟩
    have hS_i_sz : itemS_i.size ≤ 12 := by simp only [itemS_i, Proposition.size]; omega
    have hC_i_sz : itemC_i.size ≤ 12 := by simp only [itemC_i, Proposition.size]; omega
    have hL1_bound : ∀ {L1 : List (Formula (ResRFNVar n m s))},
        proofSize L1 ≤ Cae * (condItems.length + 1) * ((andList condItems).size + 1) →
        proofSize L1 ≤ 20 * Cae * (n + 1) ^ 2 := fun hsz1 =>
      scale_mul_sq_coef_le (by simpa [condItems] using hsz1) le_rfl
        (by change H.size + 1 ≤ _; omega)
    by_cases hiv : i = v
    · subst hiv
      let cond_i := Proposition.and (imp (var (qA i)) (var (qC i)))
        (imp (var (pB i)) (var (pC i)))
      let sideImp : Formula (ResRFNVar n m s) :=
        match pol with
        | true => imp (var (pB i)) (var (pC i))
        | false => imp (var (qA i)) (var (qC i))
      have hcmem : cond_i ∈ condItems :=
        List.mem_map.2 ⟨i, List.mem_finRange i, by simp [cond_i]⟩
      obtain ⟨L1, hL1, hm1, hsz1⟩ := hCae Γ condItems hcmem
      have hm1' : imp H cond_i ∈ L1 := hm1
      have hax : Frege.IsProof Γ [imp cond_i sideImp] := by
        cases pol
        · exact Frege.IsProof.nil.ax (Frege.IsAxiom.andElimL _ _)
        · exact Frege.IsProof.nil.ax (Frege.IsAxiom.andElimR _ _)
      have hcond_sz : cond_i.size ≤ 10 := by simp only [cond_i, Proposition.size]; omega
      have hside_sz : sideImp.size ≤ 3 := by
        cases pol <;> (simp only [sideImp, Proposition.size]; omega)
      obtain ⟨Lp, hLp, hmp, hszp⟩ := hCproj Γ ![H, cond_i, sideImp] M
        (forall_fin3_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
          (by dsimp only [M]; omega))
      have hmp' : imp (imp H cond_i) (imp (imp cond_i sideImp) (imp H sideImp)) ∈ Lp := hmp
      obtain ⟨L3, hL3, hm3, hsz3⟩ := hCpolV Γ
        ![var (pS i), var (qS i), var (pC i), var (qC i), var (.val i)] 1
        (forall_fin5_le le_rfl le_rfl le_rfl le_rfl le_rfl)
      have hm3' : imp sideImp (imp pivLit (imp itemS_i itemC_i)) ∈ L3 := by cases pol <;> exact hm3
      obtain ⟨L4, hL4, hm4, hsz4⟩ := hCcV Γ ![H, sideImp, pivLit, itemS_i, itemC_i] M
        (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
          (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
      have hm4' : imp (imp H sideImp)
          (imp (imp sideImp (imp pivLit (imp itemS_i itemC_i)))
            (imp itemS_i (imp pivLit (imp H itemC_i)))) ∈ L4 := hm4
      obtain ⟨L5, hL5, hm5, hsz5⟩ := hClift2 Γ ![itemS_i, pivLit, H, itemC_i, satC] M
        (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
          (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
      have hm5' : imp (imp itemS_i (imp pivLit (imp H itemC_i)))
          (imp (imp itemC_i satC) (imp itemS_i (imp pivLit (imp H satC)))) ∈ L5 := hm5
      obtain ⟨P1, hP1, hmP1, hszP1⟩ := frege_mp2 hL1 hm1' hax List.mem_cons_self hLp hmp'
      obtain ⟨P2, hP2, hmP2, hszP2⟩ := frege_mp2 hP1 hmP1 hL3 hm3' hL4 hm4'
      obtain ⟨P3, hP3, hmP3, hszP3⟩ := frege_mp2 hP2 hmP2 hL2 hm2' hL5 hm5'
      refine ⟨P3, hP3, hmP3, ?_⟩
      have hL1_le := hL1_bound hsz1
      have hL3_le : proofSize L3 ≤ CpolV * (n + 1) ^ 2 :=
        hsz3.trans (Nat.mul_le_mul_left _ h1sq)
      have hLp_le := scale_mul_le hszp hM_le
      have hL4_le := scale_mul_le hsz4 hM_le
      have hL5_le := scale_mul_le hsz5 hM_le
      simp only [proofSize_cons, proofSize_nil, Proposition.size] at hszP1 hszP2 hszP3
      have htot : (20 * Cae + Coi + 20 * Cproj + CpolV + 20 * CcV + 20 * Clift2 + 400) *
            (n + 1) ^ 2 ≤ C_br * (n + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [C_br]; omega)
      have hring : 20 * Cae * (n + 1) ^ 2 + Coi * (n + 1) ^ 2 + 20 * Cproj * (n + 1) ^ 2 +
          CpolV * (n + 1) ^ 2 + 20 * CcV * (n + 1) ^ 2 + 20 * Clift2 * (n + 1) ^ 2 +
          400 * (n + 1) ^ 2 =
          (20 * Cae + Coi + 20 * Cproj + CpolV + 20 * CcV + 20 * Clift2 + 400) *
            (n + 1) ^ 2 := by ring
      clear * - hszP1 hszP2 hszP3 hL1_le hsz2 hLp_le hL3_le hL4_le hL5_le hHsz hCsz hpiv_sz
        hS_i_sz hC_i_sz hcond_sz hside_sz h1sq hnsq htot hring
      omega
    · let cA := Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
      let cB := Proposition.and (imp (var (pB i)) (var (pC i))) (imp (var (qB i)) (var (qC i)))
      let cS := match pol with | true => cB | false => cA
      have hcA_sz : cA.size ≤ 10 := by simp only [cA, Proposition.size]; omega
      have hcB_sz : cB.size ≤ 10 := by simp only [cB, Proposition.size]; omega
      have hcmem : Proposition.and cA cB ∈ condItems :=
        List.mem_map.2 ⟨i, List.mem_finRange i, by simp [hiv, cA, cB]⟩
      obtain ⟨L1, hL1, hm1, hsz1⟩ := hCae Γ condItems hcmem
      have hm1' : imp H (Proposition.and cA cB) ∈ L1 := hm1
      obtain ⟨L3, hL3, hm3, hsz3⟩ := hCsame Γ
        ![var (pS i), var (qS i), var (pC i), var (qC i), var (.val i)] 1
        (forall_fin5_le le_rfl le_rfl le_rfl le_rfl le_rfl)
      have hm3' : imp cS (imp itemS_i itemC_i) ∈ L3 := by cases pol <;> exact hm3
      obtain ⟨L4, hL4, hm4, hsz4⟩ := hCcSide Γ ![H, cA, cB, itemS_i, itemC_i] M
        (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
          (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
      have hm4' : imp (imp H (.and cA cB))
          (imp (imp cS (imp itemS_i itemC_i)) (imp itemS_i (imp H itemC_i))) ∈ L4 := by
        cases pol <;> exact hm4
      obtain ⟨L5, hL5, hm5, hsz5⟩ := hClift Γ ![pivLit, H, itemS_i, itemC_i, satC] M
        (forall_fin5_le (by dsimp only [M]; omega) (by dsimp only [M]; omega)
          (by dsimp only [M]; omega) (by dsimp only [M]; omega) (by dsimp only [M]; omega))
      have hm5' : imp (imp itemS_i (imp H itemC_i))
          (imp (imp itemC_i satC) (imp itemS_i (imp pivLit (imp H satC)))) ∈ L5 := hm5
      obtain ⟨P1, hP1, hmP1, hszP1⟩ := frege_mp2 hL1 hm1' hL3 hm3' hL4 hm4'
      obtain ⟨P2, hP2, hmP2, hszP2⟩ := frege_mp2 hP1 hmP1 hL2 hm2' hL5 hm5'
      refine ⟨P2, hP2, hmP2, ?_⟩
      have hL1_le := hL1_bound hsz1
      have hL3_le : proofSize L3 ≤ Csame * (n + 1) ^ 2 :=
        hsz3.trans (Nat.mul_le_mul_left _ h1sq)
      have hL4_le := scale_mul_le hsz4 hM_le
      have hL5_le := scale_mul_le hsz5 hM_le
      have hcS_sz : cS.size ≤ 10 := by cases pol <;> assumption
      simp only [Proposition.size] at hszP1 hszP2
      have htot : (20 * Cae + Coi + Csame + 20 * CcSide + 20 * Clift + 400) * (n + 1) ^ 2 ≤
          C_br * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [C_br]; omega)
      have hring : 20 * Cae * (n + 1) ^ 2 + Coi * (n + 1) ^ 2 + Csame * (n + 1) ^ 2 +
          20 * CcSide * (n + 1) ^ 2 + 20 * Clift * (n + 1) ^ 2 + 400 * (n + 1) ^ 2 =
          (20 * Cae + Coi + Csame + 20 * CcSide + 20 * Clift + 400) * (n + 1) ^ 2 := by ring
      clear * - hszP1 hszP2 hL1_le hsz2 hL3_le hL4_le hL5_le hHsz hCsz hpiv_sz hS_i_sz hC_i_sz
        hcS_sz h1sq hnsq htot hring
      omega)
  exact ⟨Lpol, hLpol, by cases pol <;> exact hmPol, hszPol⟩

/-- Resolution-step soundness in `Frege`:
`resIsResolventOf pA qA pB qB pC qC v → satA → satB → satC` in `O((n + 1) ^ 3)` symbols. -/
private theorem exists_frege_resIsResolventOf_transfer :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resIsResolventOf pA qA pB qB pC qC v)
          (imp (resClauseSatOf pA qA)
            (imp (resClauseSatOf pB qB) (resClauseSatOf pC qC))) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Cpos, hCpos⟩ := exists_frege_resIsResolventOf_pol true
  obtain ⟨Cneg, hCneg⟩ := exists_frege_resIsResolventOf_pol false
  obtain ⟨Cmerge, hCmerge⟩ := frege_schema_size (k := 5)
    (imp (imp (var 3) (imp (var 0) (imp (var 1) (var 4))))
      (imp (imp (var 2) (imp (Proposition.neg (var 0)) (imp (var 1) (var 4))))
        (imp (var 1) (imp (var 2) (imp (var 3) (var 4))))))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_atom_bool,
        Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  refine ⟨Cpos + Cneg + 25 * Cmerge + 500, fun {n m s} Γ pA qA pB qB pC qC v => ?_⟩
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satA := resClauseSatOf pA qA
  let satB := resClauseSatOf pB qB
  let satC := resClauseSatOf pC qC
  have hszs : H.size ≤ 18 * n + 3 ∧ satA.size ≤ 12 * n + 1 ∧
      satB.size ≤ 12 * n + 1 ∧ satC.size ≤ 12 * n + 1 :=
    ⟨size_resIsResolventOf_le pA qA pB qB pC qC v, size_resClauseSatOf_le pA qA,
      size_resClauseSatOf_le pB qB, size_resClauseSatOf_le pC qC⟩
  obtain ⟨Lpos, hLpos, hmPos, hszPos⟩ := hCpos Γ pA qA pB qB pC qC v
  obtain ⟨Lneg, hLneg, hmNeg, hszNeg⟩ := hCneg Γ pA qA pB qB pC qC v
  let Mm := 18 * n + 10
  obtain ⟨Lm, hLm, hmm, hszm⟩ := hCmerge Γ ![var (.val v), H, satA, satB, satC] Mm
    (forall_fin5_le (by simp only [Proposition.size, Mm]; omega) (by dsimp only [Mm]; omega)
      (by dsimp only [Mm]; omega) (by dsimp only [Mm]; omega) (by dsimp only [Mm]; omega))
  have hmm' : imp (imp satB (imp (var (.val v)) (imp H satC)))
      (imp (imp satA (imp (Proposition.neg (var (.val v))) (imp H satC)))
        (imp H (imp satA (imp satB satC)))) ∈ Lm := hmm
  obtain ⟨L, hL, hm, hsz⟩ := frege_mp2 hLpos hmPos hLneg hmNeg hLm hmm'
  refine ⟨L, hL, hm, ?_⟩
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := le_pow_of_pos (by omega) (by omega)
  have hM_le : proofSize Lm ≤ 25 * Cmerge * (n + 1) ^ 3 :=
    scale_mul_le hszm (Nat.max_le.2 ⟨by omega, by dsimp only [Mm]; omega⟩)
  simp only [Proposition.size] at hsz
  rcases hszs with ⟨hHsz, hAsz, hBsz, hCsz⟩
  dsimp only [H, satA, satB, satC] at hsz hHsz hAsz hBsz hCsz
  exact res_branch3_sq_le (x₁ := proofSize Lpos) (x₂ := proofSize Lneg) (x₃ := proofSize Lm)
    (c₄ := 500) (B := (n + 1) ^ 3) (by omega) hszPos hszNeg hM_le le_rfl

/-- Empty-clause contradiction in `Frege`:
`resEmptyLineFormula t → resClauseSatOf (.posLine t) (.negLine t) → ⊥` in `O((n + 1) ^ 3)`
symbols. -/
private theorem exists_frege_resEmptyLine_contra :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s))) (t : Fin s),
      ∃ L, Frege.IsProof Γ L ∧
        imp (resEmptyLineFormula t)
          (imp (resClauseSatOf (.posLine t) (.negLine t)) ⊥) ∈ L ∧
        proofSize L ≤ C * (n + 1) ^ 3 := by
  obtain ⟨Cae, hCae⟩ := exists_frege_andList_elim
  obtain ⟨Ce1, hCe1⟩ := frege_schema_size (k := 3)
    (imp (.and (Proposition.neg (var 0)) (Proposition.neg (var 1)))
      (imp (.or (.and (var 0) (var 2)) (.and (var 1) (Proposition.neg (var 2)))) ⊥))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_or_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  obtain ⟨Ce2, hCe2⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (var 1)) (imp (imp (var 1) (imp (var 2) ⊥)) (imp (var 2) (imp (var 0) ⊥))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  obtain ⟨Cfl, hCfl⟩ := frege_res_orList_elim_flip_pow3
  let C_br : ℕ := 30 * (Cae + Ce1 + Ce2 + 30)
  refine ⟨C_br + Cfl, fun {n m s} Γ t => ?_⟩
  let E := resEmptyLineFormula (n := n) (m := m) (s := s) t
  have hEsz : E.size ≤ 10 * n + 3 := size_resEmptyLineFormula_le t
  let condItems : List (Formula (ResRFNVar n m s)) := (List.finRange n).map fun i =>
    Proposition.and (Proposition.neg (var (.posLine t i)))
      (Proposition.neg (var (.negLine t i)))
  refine hCfl (by simp) (size_resClauseSatOf_le _ _) hEsz
    (by simp [Proposition.size]) fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  let cond_i : Formula (ResRFNVar n m s) :=
    Proposition.and (Proposition.neg (var (.posLine t i)))
      (Proposition.neg (var (.negLine t i)))
  let item_i : Formula (ResRFNVar n m s) :=
    Proposition.or (Proposition.and (var (.posLine t i)) (var (.val i)))
      (Proposition.and (var (.negLine t i)) (Proposition.neg (var (.val i))))
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hCae Γ condItems (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hCe1 Γ ![var (.posLine t i), var (.negLine t i), var (.val i)]
    1 (forall_fin3_le le_rfl le_rfl le_rfl)
  obtain ⟨L3, hL3, hm3, hsz3⟩ := hCe2 Γ ![E, cond_i, item_i] (12 * n + 15)
    (forall_fin3_le (by omega) (by simp only [cond_i, Proposition.size]; omega)
      (by simp only [item_i, Proposition.size]; omega))
  have hm1' : imp E cond_i ∈ L1 := hm1
  have hm2' : imp cond_i (imp item_i ⊥) ∈ L2 := hm2
  have hm3' : imp (imp E cond_i) (imp (imp cond_i (imp item_i ⊥)) (imp item_i (imp E ⊥))) ∈
      L3 := hm3
  obtain ⟨L, hL, hm, hsz⟩ := frege_mp2 hL1 hm1' hL2 hm2' hL3 hm3'
  refine ⟨L, hL, hm, ?_⟩
  simp only [Proposition.size, cond_i, item_i] at hsz
  have h1sq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := le_pow_of_pos (by omega) (by omega)
  exact res_branch3_sq_le (x₁ := proofSize L1) (x₂ := proofSize L2) (x₃ := proofSize L3)
    (c₄ := 200) (B := (n + 1) ^ 2) (by omega)
    (scale_mul_sq_coef_le (by simpa [condItems] using hsz1) le_rfl
      (by change E.size + 1 ≤ 12 * (n + 1); omega))
    (hsz2.trans (Nat.mul_le_mul_left _ h1sq))
    (scale_mul_le (c := 15) (B := (n + 1) ^ 2) hsz3 (Nat.max_le.2 ⟨by omega, by omega⟩))
    (by dsimp only [C_br]; omega)

/-! #### Fresh extension basis `resExtBase` and polynomial-size `EF` proof of `RFN(Res)` -/

private def isResBaseVar {n m s : ℕ} : ResRFNVar n m s → Bool
  | .posInit _ _ | .negInit _ _ | .posLine _ _ | .negLine _ _ | .val _ => true
  | .extValid | .extSat | .extLine _ => false

private theorem isResBaseVar_of_mem_vars_clauseSat {n m s : ℕ}
    {p q : Fin n → ResRFNVar n m s}
    (hp : ∀ i, isResBaseVar (p i) = true) (hq : ∀ i, isResBaseVar (q i) = true)
    {v : ResRFNVar n m s} (hv : v ∈ (resClauseSatOf p q).atoms) : isResBaseVar v = true := by
  simp only [resClauseSatOf, mem_atoms_orList_iff, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hv
  simp only [Proposition.atoms, List.append_nil,
    List.mem_append, List.mem_singleton] at hvi
  rcases hvi with (rfl | rfl) | (rfl | rfl)
  · exact hp i
  · rfl
  · exact hq i
  · rfl

private theorem isResBaseVar_of_mem_vars_cnfSat {n m s : ℕ} {v : ResRFNVar n m s}
    (hv : v ∈ (resCnfSatFormula n m s).atoms) : isResBaseVar v = true := by
  simp only [resCnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
    true_and] at hv
  obtain ⟨_, ⟨j, rfl⟩, hvj⟩ := hv
  exact isResBaseVar_of_mem_vars_clauseSat (fun _ => rfl) (fun _ => rfl) hvj

private theorem isResBaseVar_of_mem_vars_sameClause {n m s : ℕ}
    {pA qA pC qC : Fin n → ResRFNVar n m s}
    (hpA : ∀ i, isResBaseVar (pA i) = true) (hqA : ∀ i, isResBaseVar (qA i) = true)
    (hpC : ∀ i, isResBaseVar (pC i) = true) (hqC : ∀ i, isResBaseVar (qC i) = true)
    {v : ResRFNVar n m s} (hv : v ∈ (resSameClause pA qA pC qC).atoms) :
    isResBaseVar v = true := by
  simp only [resSameClause, mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hv
  simp only [Proposition.atoms, List.mem_append,
    List.mem_singleton] at hvi
  rcases hvi with (rfl | rfl) | (rfl | rfl)
  · exact hpA i
  · exact hpC i
  · exact hqA i
  · exact hqC i

private theorem isResBaseVar_of_mem_vars_isResolvent {n m s : ℕ}
    {pA qA pB qB pC qC : Fin n → ResRFNVar n m s} {w : Fin n}
    (hpA : ∀ i, isResBaseVar (pA i) = true) (hqA : ∀ i, isResBaseVar (qA i) = true)
    (hpB : ∀ i, isResBaseVar (pB i) = true) (hqB : ∀ i, isResBaseVar (qB i) = true)
    (hpC : ∀ i, isResBaseVar (pC i) = true) (hqC : ∀ i, isResBaseVar (qC i) = true)
    {v : ResRFNVar n m s} (hv : v ∈ (resIsResolventOf pA qA pB qB pC qC w).atoms) :
    isResBaseVar v = true := by
  simp only [resIsResolventOf, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
    true_and] at hv
  obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hv
  split_ifs at hvi
  · simp only [Proposition.atoms, List.mem_append,
      List.mem_singleton] at hvi
    rcases hvi with (rfl | rfl) | (rfl | rfl)
    · exact hqA i
    · exact hqC i
    · exact hpB i
    · exact hpC i
  · simp only [Proposition.atoms, List.mem_append,
      List.mem_singleton] at hvi
    rcases hvi with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))
    · exact hpA i
    · exact hpC i
    · exact hqA i
    · exact hqC i
    · exact hpB i
    · exact hpC i
    · exact hqB i
    · exact hqC i

private theorem isResBaseVar_of_mem_vars_proofValid {n m s : ℕ} {hs : 0 < s}
    {v : ResRFNVar n m s} (hv : v ∈ (resProofValidFormula n m s hs).atoms) :
    isResBaseVar v = true := by
  simp only [resProofValidFormula, Proposition.atoms, List.mem_append] at hv
  rcases hv with hSteps | hEmpty
  · simp only [mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and] at hSteps
    obtain ⟨_, ⟨t, rfl⟩, hvt⟩ := hSteps
    simp only [resStepValidFormula, Proposition.atoms, List.mem_append, mem_atoms_orList_iff,
      List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hvt
    rcases hvt with ⟨_, ⟨j, rfl⟩, hvs⟩ | ⟨_, ⟨a, b, w, rfl⟩, hvr⟩
    · exact isResBaseVar_of_mem_vars_sameClause (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) hvs
    · exact isResBaseVar_of_mem_vars_isResolvent (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hvr
  · simp only [resEmptyLineFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
      true_and] at hEmpty
    obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hEmpty
    simp only [Proposition.atoms, List.append_nil, List.mem_append,
      List.mem_singleton] at hvi
    rcases hvi with rfl | rfl <;> rfl

private theorem ef_isProof_ext_list {V : Type*} {φ : Formula V}
    (xs : List (V × Formula V))
    (hNodup : (xs.map Prod.fst).Nodup)
    (hFresh : ∀ p ∈ xs, p.1 ∉ φ.atoms ∧ ∀ q ∈ xs, p.1 ∉ q.2.atoms) :
    IsProof ([] : List (Formula V)) φ (xs.map fun p => Formula.iff (var p.1) p.2) := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup ⊢
    obtain ⟨hNotMem, hNodup'⟩ := hNodup
    have hp := hFresh p List.mem_cons_self
    have hprev := ih hNodup' fun q hq =>
      ⟨(hFresh q (List.mem_cons_of_mem _ hq)).1,
        fun r hr => (hFresh q (List.mem_cons_of_mem _ hq)).2 r (List.mem_cons_of_mem _ hr)⟩
    refine hprev.ext (hp.2 p List.mem_cons_self) (by simp) hp.1 fun χ hχ => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hχ
    intro hmem
    rcases mem_atoms_iff.1 hmem with hleft | hright
    · simp only [Proposition.atoms, List.mem_singleton] at hleft
      exact hNotMem (List.mem_map.2 ⟨q, hq, hleft.symm⟩)
    · exact hp.2 q (List.mem_cons_of_mem _ hq) hright

private def resExtPairs (n m s : ℕ) (hs : 0 < s) :
    List (ResRFNVar n m s × Formula (ResRFNVar n m s)) :=
  (.extValid, resProofValidFormula n m s hs) ::
  (.extSat, resCnfSatFormula n m s) ::
  ((List.finRange s).map fun t => (.extLine t, resClauseSatOf (.posLine t) (.negLine t)))

private def resExtBase (n m s : ℕ) (hs : 0 < s) : List (Formula (ResRFNVar n m s)) :=
  (resExtPairs n m s hs).map fun p => Formula.iff (var p.1) p.2

private theorem isProof_resExtBase (n m s : ℕ) (hs : 0 < s) :
    IsProof ([] : List (Formula (ResRFNVar n m s))) (rfnResolution n m s hs)
      (resExtBase n m s hs) := by
  refine ef_isProof_ext_list (resExtPairs n m s hs) ?_ ?_
  · simp only [resExtPairs, List.map_cons, List.map_map, Function.comp_def,
      List.nodup_cons, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | ⟨t, h⟩) <;> cases h
    · rintro ⟨t, h⟩; cases h
    · exact (List.nodup_finRange s).map fun _ _ h => ResRFNVar.extLine.inj h
  · intro p hp
    have hp_not_base : isResBaseVar p.1 = false := by
      simp only [resExtPairs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with rfl | rfl | ⟨t, rfl⟩ <;> rfl
    have hq_base : ∀ q ∈ resExtPairs n m s hs, ∀ v ∈ q.2.atoms, isResBaseVar v = true := by
      intro q hq v hv
      simp only [resExtPairs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with rfl | rfl | ⟨t, rfl⟩
      · exact isResBaseVar_of_mem_vars_proofValid (hs := hs) hv
      · exact isResBaseVar_of_mem_vars_cnfSat hv
      · exact isResBaseVar_of_mem_vars_clauseSat (fun _ => rfl) (fun _ => rfl) hv
    refine ⟨fun hmem => ?_, fun q hq hmem => ?_⟩
    · simp only [rfnResolution, Proposition.atoms, List.append_nil,
        List.mem_append] at hmem
      have htrue : isResBaseVar p.1 = true := hmem.elim
        (isResBaseVar_of_mem_vars_proofValid (hs := hs)) isResBaseVar_of_mem_vars_cnfSat
      rw [hp_not_base] at htrue; cases htrue
    · have htrue := hq_base q hq p.1 hmem
      rw [hp_not_base] at htrue; cases htrue

private theorem proofSize_resExtBase_le (n m s : ℕ) (hs : 0 < s) :
    proofSize (resExtBase n m s hs) ≤ 250 * (n + m + s + 1) ^ 5 := by
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN2 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  simp only [resExtBase, resExtPairs, List.map_cons, List.map_map,
    Function.comp_def, proofSize_cons, Formula.size_iff, Proposition.size]
  have hV := size_resProofValidFormula_le n m s hs
  have hS := size_resCnfSatFormula_le n m s
  have hLine := proofSize_le_mul_length ((List.finRange s).map fun t =>
      Formula.iff (var (ResRFNVar.extLine (n := n) (m := m) (s := s) t))
        (resClauseSatOf (.posLine t) (.negLine t))) (24 * n + 7) fun φ hφ => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hφ
    have hcl := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
    simp only [Formula.size_iff, Proposition.size]; omega
  simp only [List.length_map, List.length_finRange] at hLine
  have hV2 : 2 * (resProofValidFormula n m s hs).size ≤ 120 * N ^ 5 := by dsimp only [N]; omega
  have hS2 : 2 * (resCnfSatFormula n m s).size ≤ 2 * (14 * (m + 1) * (n + 1)) :=
    Nat.mul_le_mul_left 2 hS
  have h1 : 2 * (14 * (m + 1) * (n + 1)) + s * (24 * n + 7) + 10 ≤
      100 * N ^ 2 := by dsimp only [N]; nlinarith
  have h2 : 100 * N ^ 2 ≤ 100 * N ^ 5 := Nat.mul_le_mul_left 100 hN2
  dsimp only [N] at hV2 h1 h2 ⊢
  omega

/-- Initial-clause half of the inductive step: given `resExtBase n m s hs`, derive in `Frege` that
if line `t` equals some initial clause, then `extValid → extSat → extLine t`. -/
private theorem exists_frege_resStep_left :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (t : Fin s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      ∃ L, Frege.IsProof Γ L ∧
        imp (orList ((List.finRange m).map fun j =>
          resSameClause (n := n) (m := m) (s := s)
            (.posInit j) (.negInit j) (.posLine t) (.negLine t)))
          (imp (var .extValid) (imp (var .extSat) (var (.extLine t)))) ∈ L ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 7 := by
  obtain ⟨Cae, hCae⟩ := exists_frege_andList_elim
  obtain ⟨Csame, hCsame⟩ := exists_frege_resSameClause_transfer
  obtain ⟨Cinit, hCinit⟩ := frege_schema_size (k := 5)
    (imp (Formula.iff (var 0) (var 1))
      (imp (imp (var 1) (var 2))
        (imp (imp (var 3) (imp (var 2) (var 4)))
          (imp (var 3) (imp (var 0) (var 4))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Cwrap1, hCwrap1⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (Formula.iff (var 3) (var 2))
        (imp (var 0) (imp (var 4) (imp (var 1) (var 3))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  let C_b : ℕ := 20 * (Cae + Csame + Cinit + Cwrap1 + 100)
  refine ⟨C_b + 800, fun {n m s} hs t Γ hExtΓ => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let invT : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hinvT_sz : invT.size = 5 := rfl
  have hExtSat_mem : Formula.iff (var .extSat) (resCnfSatFormula n m s) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  have hExtLine_mem : Formula.iff (var (.extLine t))
      (resClauseSatOf (.posLine t) (.negLine t)) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  let leftItems := (List.finRange m).map fun j =>
    resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j) (.posLine t) (.negLine t)
  let cnfItems := (List.finRange m).map fun j =>
    resClauseSatOf (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
  have hLeftBranch : ∀ x ∈ leftItems, ∃ L, Frege.IsProof Γ L ∧ imp x invT ∈ L ∧
      proofSize L ≤ C_b * N ^ 3 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    let H := resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j) (.posLine t)
      (.negLine t)
    let satJ := resClauseSatOf (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
    let satT := resClauseSatOf (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
    obtain ⟨L1, hL1, hm1, hsz1⟩ := hCae Γ cnfItems (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
    have hm1' : imp (resCnfSatFormula n m s) satJ ∈ L1 := hm1
    obtain ⟨L2, hL2, hm2, hsz2⟩ := hCsame Γ (.posInit j) (.negInit j) (.posLine t) (.negLine t)
    have hm2' : imp H (imp satJ satT) ∈ L2 := hm2
    let Mi := 15 * N ^ 2
    have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
    have hMi_le : max 1 Mi ≤ 15 * N ^ 2 := by dsimp only [Mi]; omega
    have hS_sz := size_resCnfSatFormula_le n m s
    have hJ_sz := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
    have hT_sz := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
    have hH_sz := size_resSameClause_le (n := n) (m := m) (s := s)
      (.posInit j) (.negInit j) (.posLine t) (.negLine t)
    have hmnN2 : (m + 1) * (n + 1) ≤ N ^ 2 := by dsimp only [N]; nlinarith
    have hnN2 : n + 1 ≤ N ^ 2 := by dsimp only [N]; nlinarith
    have hS_Mi : (resCnfSatFormula n m s).size ≤ Mi := by
      have h14 : 14 * (m + 1) * (n + 1) ≤ 14 * N ^ 2 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left 14 hmnN2
      dsimp only [Mi]; omega
    obtain ⟨L3, hL3, hm3, hsz3⟩ := hCinit Γ
      ![var .extSat, resCnfSatFormula n m s, satJ, H, satT] Mi
      (forall_fin5_le (by simp only [Proposition.size, Mi]; omega) hS_Mi
        (by dsimp only [satJ, Mi]; omega) (by dsimp only [H, Mi]; omega)
        (by dsimp only [satT, Mi]; omega))
    have hm3' : imp (Formula.iff (var .extSat) (resCnfSatFormula n m s))
        (imp (imp (resCnfSatFormula n m s) satJ)
          (imp (imp H (imp satJ satT)) (imp H (imp (var .extSat) satT)))) ∈ L3 := hm3
    obtain ⟨L4, hL4, hm4, hsz4⟩ := hCwrap1 Γ
      ![H, var .extSat, satT, var (.extLine t), var .extValid] Mi
      (forall_fin5_le (by dsimp only [H, Mi]; omega) (by simp only [Proposition.size, Mi]; omega)
        (by dsimp only [satT, Mi]; omega) (by simp only [Proposition.size, Mi]; omega)
        (by simp only [Proposition.size, Mi]; omega))
    have hm4' : imp (imp H (imp (var .extSat) satT))
        (imp (Formula.iff (var (.extLine t)) satT) (imp H invT)) ∈ L4 := hm4
    obtain ⟨P1, hP1, hmP1, hszP1⟩ := frege_mp3
      (Frege.IsProof.nil.hyp hExtSat_mem) List.mem_cons_self hL1 hm1' hL2 hm2' hL3 hm3'
    obtain ⟨P2, hP2, hmP2, hszP2⟩ := frege_mp2
      hP1 hmP1 (Frege.IsProof.nil.hyp hExtLine_mem) List.mem_cons_self hL4 hm4'
    refine ⟨P2, hP2, hmP2, ?_⟩
    have hN23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by omega)
    have h1 : proofSize L1 ≤ 15 * Cae * N ^ 3 := by
      have hlen : cnfItems.length = m := by simp [cnfItems]
      rw [hlen] at hsz1
      have ha : (m + 1) * ((andList cnfItems).size + 1) ≤ 15 * N ^ 3 := by
        change (m + 1) * ((resCnfSatFormula n m s).size + 1) ≤ _
        have h14 : 14 * (m + 1) * (n + 1) ≤ 14 * N ^ 2 := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 14 hmnN2
        calc (m + 1) * ((resCnfSatFormula n m s).size + 1) ≤ N * (15 * N ^ 2) :=
              Nat.mul_le_mul (by dsimp only [N]; omega) (by omega)
          _ = 15 * N ^ 3 := by ring
      exact scale_mul_le (by rw [← mul_assoc]; exact hsz1) ha
    have h2 : proofSize L2 ≤ Csame * N ^ 3 :=
      hsz2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N]; omega) 3))
    have hMi3 : max 1 Mi ≤ 15 * N ^ 3 := hMi_le.trans (Nat.mul_le_mul_left 15 hN23)
    have h3 : proofSize L3 ≤ 15 * Cinit * N ^ 3 := scale_mul_le hsz3 hMi3
    have h4 : proofSize L4 ≤ 15 * Cwrap1 * N ^ 3 := scale_mul_le hsz4 hMi3
    have h1N3 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
    simp only [proofSize_cons, proofSize_nil, invT, Formula.size_iff, Proposition.size]
      at hszP1 hszP2
    have htot : (15 * Cae + Csame + 15 * Cinit + 15 * Cwrap1 + 500) * N ^ 3 ≤ C_b * N ^ 3 :=
      Nat.mul_le_mul_right _ (by dsimp only [C_b]; omega)
    have hring : 15 * Cae * N ^ 3 + Csame * N ^ 3 + 15 * Cinit * N ^ 3 + 15 * Cwrap1 * N ^ 3 +
        500 * N ^ 3 = (15 * Cae + Csame + 15 * Cinit + 15 * Cwrap1 + 500) * N ^ 3 := by ring
    dsimp only [satJ, satT, H, Mi] at hS_Mi hJ_sz hT_sz hH_sz hszP1 hszP2
    clear * - hszP1 hszP2 h1 h2 h3 h4 hS_Mi hJ_sz hT_sz hH_sz hnN2 hN23 h1N3 htot hring
    omega
  have hlenL : leftItems.length ≤ N ^ 3 := by
    simp only [leftItems, List.length_map, List.length_finRange]
    exact (by dsimp only [N]; omega : m ≤ N).trans (le_pow_of_pos hN1 (by omega))
  exact frege_orList_elim_pow7 hN1 hlenL
    ((size_resStep_left_le t).trans (Nat.mul_le_mul_right _ (by omega)))
    (by rw [hinvT_sz]) hLeftBranch

/-- Polymorphic `Frege` combiner for a single resolution branch: given the five schema instances
`L2..L6` and `L1` deriving `H → satA → satB → satT`, derive `H → eV → eS → eT` in
`proofSize L1 + ... + 200 * (M + 1)` symbols. -/
private theorem frege_res_branch_combine {V : Type*}
    (Γ : List (Formula V)) (H satA satB satT eV eS eA eB eT : Formula V)
    (L1 L2 L3 L4 L5 L6 : List (Formula V)) (M : ℕ)
    (hL1 : Frege.IsProof Γ L1) (hm1 : imp H (imp satA (imp satB satT)) ∈ L1)
    (hL2 : Frege.IsProof Γ L2)
    (hm2 : imp (imp H (imp satA (imp satB satT)))
      (imp (Formula.iff eT satT) (imp H (imp satA (imp satB eT)))) ∈ L2)
    (hL3 : Frege.IsProof Γ L3)
    (hm3 : imp (imp eV (imp eS eA)) (imp (Formula.iff eA satA) (imp eV (imp eS satA))) ∈ L3)
    (hL4 : Frege.IsProof Γ L4)
    (hm4 : imp (imp eV (imp eS eB)) (imp (Formula.iff eB satB) (imp eV (imp eS satB))) ∈ L4)
    (hL5 : Frege.IsProof Γ L5)
    (hm5 : imp (imp H (imp satA (imp satB eT)))
      (imp H (imp (imp eS satA) (imp (imp eS satB) (imp eS eT)))) ∈ L5)
    (hL6 : Frege.IsProof Γ L6)
    (hm6 : imp (imp H (imp (imp eS satA) (imp (imp eS satB) (imp eS eT))))
      (imp (imp eV (imp eS satA))
        (imp (imp eV (imp eS satB)) (imp H (imp eV (imp eS eT))))) ∈ L6)
    (hEaΓ : Formula.iff eA satA ∈ Γ) (hEbΓ : Formula.iff eB satB ∈ Γ)
    (hEtΓ : Formula.iff eT satT ∈ Γ)
    (hInvAΓ : imp eV (imp eS eA) ∈ Γ) (hInvBΓ : imp eV (imp eS eB) ∈ Γ)
    (hH : H.size ≤ M) (hA : satA.size ≤ M) (hB : satB.size ≤ M) (hT : satT.size ≤ M)
    (heV : eV.size ≤ M) (heS : eS.size ≤ M)
    (heA : eA.size ≤ M) (heB : eB.size ≤ M) (heT : eT.size ≤ M) :
    ∃ L : List (Formula V), Frege.IsProof Γ L ∧
      imp H (imp eV (imp eS eT)) ∈ L ∧
      proofSize L ≤ proofSize L1 + proofSize L2 + proofSize L3 + proofSize L4 +
        proofSize L5 + proofSize L6 + 200 * (M + 1) := by
  obtain ⟨P1, hP1, hmP1, hsz1⟩ := frege_mp2 hL1 hm1 (Frege.IsProof.nil.hyp hEtΓ) List.mem_cons_self
    hL2 hm2
  obtain ⟨P2, hP2, hmP2, hsz2⟩ := frege_mp2 (Frege.IsProof.nil.hyp hInvAΓ) List.mem_cons_self
    (Frege.IsProof.nil.hyp hEaΓ) List.mem_cons_self hL3 hm3
  obtain ⟨P3, hP3, hmP3, hsz3⟩ := frege_mp2 (Frege.IsProof.nil.hyp hInvBΓ) List.mem_cons_self
    (Frege.IsProof.nil.hyp hEbΓ) List.mem_cons_self hL4 hm4
  obtain ⟨P4, hP4, hmP4, hsz4⟩ := frege_mp hP1 hmP1 hL5 hm5
  obtain ⟨P5, hP5, hmP5, hsz5⟩ := frege_mp3 hP4 hmP4 hP2 hmP2 hP3 hmP3 hL6 hm6
  refine ⟨P5, hP5, hmP5, ?_⟩
  simp only [proofSize_cons, proofSize_nil, Formula.size_iff, Proposition.size]
    at hsz1 hsz2 hsz3 hsz4 hsz5
  clear * - hsz1 hsz2 hsz3 hsz4 hsz5 hH hA hB hT heV heS heA heB heT
  linarith

/-- Resolution half of the inductive step: given `resExtBase n m s hs` and the invariants for
`a < k`, derive in `Frege` that if line `k` is a resolvent of two earlier lines, then
`extValid → extSat → extLine k`. -/
private theorem exists_frege_resStep_right :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ a : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨a.val, a.isLt.trans hk⟩))) ∈ Γ) →
      ∃ L, Frege.IsProof Γ L ∧
        imp (orList ((List.finRange k).flatMap fun a =>
          (List.finRange k).flatMap fun b =>
            (List.finRange n).map fun v =>
              resIsResolventOf (n := n) (m := m) (s := s)
                (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
                (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
                (.posLine ⟨k, hk⟩) (.negLine ⟨k, hk⟩) v))
          (imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩)))) ∈ L ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 7 := by
  obtain ⟨Cres, hCres⟩ := exists_frege_resIsResolventOf_transfer
  obtain ⟨Cres1, hCres1⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (Formula.iff (var 4) (var 3))
        (imp (var 0) (imp (var 1) (imp (var 2) (var 4))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Cres2, hCres2⟩ := frege_schema_size (k := 4)
    (imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (Formula.iff (var 2) (var 3))
        (imp (var 0) (imp (var 1) (var 3)))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  obtain ⟨Cres3, hCres3⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (var 0)
        (imp (imp (var 4) (var 1))
          (imp (imp (var 4) (var 2)) (imp (var 4) (var 3))))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Cres4, hCres4⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (imp (var 1) (imp (var 2) (var 3))))
      (imp (imp (var 4) (var 1))
        (imp (imp (var 4) (var 2)) (imp (var 0) (imp (var 4) (var 3))))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  let C_b : ℕ := Cres + 25 * (Cres1 + 2 * Cres2 + Cres3 + 3 * Cres4 + 200) + 100
  refine ⟨C_b + 800, fun {n m s} hs k hk Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let t : Fin s := ⟨k, hk⟩
  let invT : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hinvT_sz : invT.size = 5 := rfl
  have hExtLine_mem : ∀ u : Fin s,
      Formula.iff (var (.extLine u)) (resClauseSatOf (.posLine u) (.negLine u)) ∈ Γ := fun u =>
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  let rightItems := (List.finRange k).flatMap fun a =>
    (List.finRange k).flatMap fun b =>
      (List.finRange n).map fun v =>
        resIsResolventOf (n := n) (m := m) (s := s)
          (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
          (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
          (.posLine t) (.negLine t) v
  have hRightBranch : ∀ x ∈ rightItems, ∃ L, Frege.IsProof Γ L ∧ imp x invT ∈ L ∧
      proofSize L ≤ C_b * N ^ 3 := by
    intro x hx
    simp only [rightItems, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨a, b, v, rfl⟩ := hx
    let a' : Fin s := ⟨a.val, a.isLt.trans hk⟩
    let b' : Fin s := ⟨b.val, b.isLt.trans hk⟩
    let H := resIsResolventOf (n := n) (m := m) (s := s)
      (.posLine a') (.negLine a') (.posLine b') (.negLine b') (.posLine t) (.negLine t) v
    let satA := resClauseSatOf (n := n) (m := m) (s := s) (.posLine a') (.negLine a')
    let satB := resClauseSatOf (n := n) (m := m) (s := s) (.posLine b') (.negLine b')
    let satT := resClauseSatOf (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
    obtain ⟨L1, hL1, hm1, hsz1⟩ :=
      hCres Γ (.posLine a') (.negLine a') (.posLine b') (.negLine b') (.posLine t) (.negLine t) v
    have hHsz := size_resIsResolventOf_le (n := n) (m := m) (s := s)
      (.posLine a') (.negLine a') (.posLine b') (.negLine b') (.posLine t) (.negLine t) v
    have hAsz := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine a') (.negLine a')
    have hBsz := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine b') (.negLine b')
    have hTsz := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
    let Mr := 21 * N
    have hHM : H.size ≤ Mr := by dsimp only [H, Mr, N]; omega
    have hAM : satA.size ≤ Mr := by dsimp only [satA, Mr, N]; omega
    have hBM : satB.size ≤ Mr := by dsimp only [satB, Mr, N]; omega
    have hTM : satT.size ≤ Mr := by dsimp only [satT, Mr, N]; omega
    have h1M : (1 : ℕ) ≤ Mr := by dsimp only [Mr, N]; omega
    obtain ⟨L2, hL2, hm2, hsz2⟩ := hCres1 Γ ![H, satA, satB, satT, var (.extLine t)] Mr
      (forall_fin5_le hHM hAM hBM hTM h1M)
    obtain ⟨L3, hL3, hm3, hsz3⟩ := hCres2 Γ ![var .extValid, var .extSat, var (.extLine a'), satA]
      Mr (forall_fin4_le h1M h1M h1M hAM)
    obtain ⟨L4, hL4, hm4, hsz4⟩ := hCres2 Γ ![var .extValid, var .extSat, var (.extLine b'), satB]
      Mr (forall_fin4_le h1M h1M h1M hBM)
    obtain ⟨L5, hL5, hm5, hsz5⟩ := hCres3 Γ ![H, satA, satB, var (.extLine t), var .extSat] Mr
      (forall_fin5_le hHM hAM hBM h1M h1M)
    obtain ⟨L6, hL6, hm6, hsz6⟩ := hCres4 Γ
      ![H, imp (var .extSat) satA, imp (var .extSat) satB,
        imp (var .extSat) (var (.extLine t)), var .extValid] (2 * Mr + 1)
      (forall_fin5_le (hHM.trans (by omega))
        (by simp only [Proposition.size]; clear * - hAM; omega)
        (by simp only [Proposition.size]; clear * - hBM; omega)
        (by simp only [Proposition.size]; clear * - h1M; omega)
        (by simp only [Proposition.size]; clear * - h1M; omega))
    obtain ⟨L, hL, hmL, hszL⟩ := frege_res_branch_combine Γ H satA satB satT
      (var .extValid) (var .extSat) (var (.extLine a')) (var (.extLine b')) (var (.extLine t))
      L1 L2 L3 L4 L5 L6 Mr hL1 hm1 hL2 hm2 hL3 hm3 hL4 hm4 hL5 hm5 hL6 hm6
      (hExtLine_mem a') (hExtLine_mem b') (hExtLine_mem t) (hPrev a) (hPrev b)
      hHM hAM hBM hTM h1M h1M h1M h1M h1M
    refine ⟨L, hL, hmL, ?_⟩
    have hN13 : N ≤ N ^ 3 := le_pow_of_pos hN1 (by omega)
    have hMr1 : max 1 Mr ≤ 25 * N ^ 3 := Nat.max_le.2 ⟨by omega, by dsimp only [Mr]; omega⟩
    have hMr2 : max 1 (2 * Mr + 1) ≤ 75 * N ^ 3 :=
      Nat.max_le.2 ⟨by omega, by dsimp only [Mr]; omega⟩
    have h1 : proofSize L1 ≤ Cres * N ^ 3 :=
      hsz1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N]; omega) 3))
    have h2 : proofSize L2 ≤ 25 * Cres1 * N ^ 3 := scale_mul_le hsz2 hMr1
    have h3 : proofSize L3 ≤ 25 * Cres2 * N ^ 3 := scale_mul_le hsz3 hMr1
    have h4 : proofSize L4 ≤ 25 * Cres2 * N ^ 3 := scale_mul_le hsz4 hMr1
    have h5 : proofSize L5 ≤ 25 * Cres3 * N ^ 3 := scale_mul_le hsz5 hMr1
    have h6 : proofSize L6 ≤ 75 * Cres4 * N ^ 3 := scale_mul_le hsz6 hMr2
    have h7 : 200 * (Mr + 1) ≤ 5000 * N ^ 3 := by dsimp only [Mr]; clear * - hN1 hN13; omega
    have hring : Cres * N ^ 3 + 25 * Cres1 * N ^ 3 + 25 * Cres2 * N ^ 3 + 25 * Cres2 * N ^ 3 +
        25 * Cres3 * N ^ 3 + 75 * Cres4 * N ^ 3 + 5000 * N ^ 3 ≤ C_b * N ^ 3 := by
      calc _ = (Cres + 25 * (Cres1 + 2 * Cres2 + Cres3 + 3 * Cres4 + 200)) * N ^ 3 := by ring
        _ ≤ C_b * N ^ 3 := Nat.mul_le_mul_right _ (Nat.le_add_right _ 100)
    clear * - hszL h1 h2 h3 h4 h5 h6 h7 hring
    omega
  have hlenR' : rightItems.length ≤ N ^ 3 := by
    have hsN : s ≤ N := by dsimp only [N]; omega
    have hnN : n ≤ N := by dsimp only [N]; omega
    calc rightItems.length ≤ s * s * n := length_resStep_right_le t
      _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hsN hsN) hnN
      _ = N ^ 3 := by ring
  exact frege_orList_elim_pow7 hN1 hlenR'
    ((size_resStep_right_le t).trans (Nat.mul_le_mul_right _ (by omega)))
    (by rw [hinvT_sz]) hRightBranch

/-- Single inductive step in `Frege`: given `resExtBase n m s hs` and the constant-size line truth
invariants `extValid → extSat → extLine a` for all `a < k`, derive `extValid → extSat → extLine k`
in `O((n + m + s + 1) ^ 7)` `Frege` symbols. -/
private theorem exists_frege_resStep_ind :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ a : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨a.val, a.isLt.trans hk⟩))) ∈ Γ) →
      ∃ L, Frege.IsProof Γ L ∧
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩))) ∈ L ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 7 := by
  obtain ⟨Cae, hCae⟩ := exists_frege_andList_elim
  obtain ⟨Cleft, hCleft⟩ := exists_frege_resStep_left
  obtain ⟨Cright, hCright⟩ := exists_frege_resStep_right
  obtain ⟨Cext, hCext⟩ := frege_schema_size (k := 4)
    (imp (Formula.iff (var 0) (.and (var 1) (var 2)))
      (imp (imp (var 1) (var 3)) (imp (var 0) (var 3))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  obtain ⟨Cfin, hCfin⟩ := frege_schema_size (k := 4)
    (imp (imp (var 0) (var 1))
      (imp (imp (var 1) (imp (var 0) (imp (var 2) (var 3))))
        (imp (var 0) (imp (var 2) (var 3)))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  refine ⟨65 * Cae + 60 * Cext + 40 * Cfin + Cleft + Cright + 2000,
    fun {n m s} hs k hk Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let stepItems := (List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s))
  let t : Fin s := ⟨k, hk⟩
  let invT : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hExtValid_mem : Formula.iff (var .extValid) (resProofValidFormula n m s hs) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  obtain ⟨L_aelim, hL_aelim, hm_aelim, hsz_aelim⟩ :=
    hCae Γ stepItems (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
  let Mv := 60 * N ^ 5
  have hPV := size_resProofValidFormula_le n m s hs
  let stepF := resStepValidFormula (n := n) (m := m) (s := s) t
  have hStepSz : stepF.size ≤ 40 * N ^ 4 := size_resStepValidFormula_le t
  have hN45 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hAndSteps_sz : (andList stepItems).size ≤ Mv := by
    simp only [resProofValidFormula, Proposition.size] at hPV
    dsimp only [stepItems, Mv, N]; omega
  have hEmpLast_sz : (resEmptyLineFormula (n := n) (m := m) (s := s)
      ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩).size ≤ Mv := by
    simp only [resProofValidFormula, Proposition.size] at hPV
    dsimp only [Mv, N]; omega
  obtain ⟨L_ext, hL_ext, hm_ext, hsz_ext⟩ := hCext Γ
    ![var .extValid, andList stepItems,
      resEmptyLineFormula (n := n) (m := m) (s := s) ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩,
      stepF] Mv
    (forall_fin4_le (by simp only [Proposition.size, Mv]; omega) hAndSteps_sz hEmpLast_sz
      (by dsimp only [Mv]; omega))
  have hm_ext' : imp (Formula.iff (var .extValid) (resProofValidFormula n m s hs))
      (imp (imp (andList stepItems) stepF) (imp (var .extValid) stepF)) ∈ L_ext := hm_ext
  obtain ⟨L_vstep, hL_vstep, hm_vstep, hsz_vstep⟩ := frege_mp2
    (Frege.IsProof.nil.hyp hExtValid_mem) List.mem_cons_self hL_aelim hm_aelim hL_ext hm_ext'
  obtain ⟨Lleft, hLleft, hmLeft, hszLeft⟩ := hCleft hs t Γ hExtΓ
  obtain ⟨Lright, hLright, hmRight, hszRight⟩ := hCright hs k hk Γ hExtΓ hPrev
  obtain ⟨Lfin, hLfin, hmFin, hszFin⟩ := hCfin Γ
    ![var .extValid, stepF, var .extSat, var (.extLine t)] (40 * N ^ 4)
    (forall_fin4_le (by simp only [Proposition.size]; omega) hStepSz
      (by simp only [Proposition.size]; omega) (by simp only [Proposition.size]; omega))
  have hmFin' : imp (imp (var .extValid) stepF) (imp (imp stepF invT) invT) ∈ Lfin := hmFin
  obtain ⟨Lstep, hLstep, hmStep, hszStep⟩ := frege_mp2 hLleft hmLeft hLright hmRight
    (Frege.IsProof.nil.ax (Frege.IsAxiom.orElim _ _ invT)) List.mem_cons_self
  obtain ⟨Lout, hLout, hmOut, hszOut⟩ := frege_mp2 hL_vstep hm_vstep hLstep hmStep hLfin hmFin'
  refine ⟨Lout, hLout, hmOut, ?_⟩
  have hN47 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have hN57 : N ^ 5 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have hN67 : N ^ 6 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N7 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
  have hL_aelim_le : proofSize L_aelim ≤ 65 * Cae * N ^ 7 := by
    have ha : (s + 1) * ((andList stepItems).size + 1) ≤ 65 * N ^ 7 := by
      have h1 : (s + 1) * ((andList stepItems).size + 1) ≤ 65 * N ^ 6 := by
        calc _ ≤ N * (65 * N ^ 5) :=
              Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [Mv] at hAndSteps_sz; omega)
          _ = 65 * N ^ 6 := by ring
      exact h1.trans (Nat.mul_le_mul_left 65 hN67)
    have hsz_ae : proofSize L_aelim ≤ Cae * ((s + 1) * ((andList stepItems).size + 1)) := by
      simp only [stepItems, List.length_map, List.length_finRange] at hsz_aelim
      rw [← mul_assoc]
      exact hsz_aelim
    exact scale_mul_le hsz_ae ha
  have hL_ext_le : proofSize L_ext ≤ 60 * Cext * N ^ 7 :=
    scale_mul_le hsz_ext (Nat.max_le.2
      ⟨by omega, by dsimp only [Mv]; exact Nat.mul_le_mul_left 60 hN57⟩)
  have hLfin_le : proofSize Lfin ≤ 40 * Cfin * N ^ 7 :=
    scale_mul_le hszFin (Nat.max_le.2 ⟨by omega, Nat.mul_le_mul_left 40 hN47⟩)
  have hLeftSz : _ ≤ 15 * N ^ 4 := size_resStep_left_le (n := n) (m := m) (s := s) t
  have hRightSz : _ ≤ 24 * N ^ 4 := size_resStep_right_le (n := n) (m := m) (s := s) t
  have hszLeft' : proofSize Lleft ≤ Cleft * N ^ 7 := hszLeft
  have hszRight' : proofSize Lright ≤ Cright * N ^ 7 := hszRight
  dsimp only [t] at hLeftSz hRightSz
  simp only [proofSize_cons, proofSize_nil, Formula.size_iff, Proposition.size, invT]
    at hsz_vstep hszStep hszOut
  dsimp only [t, stepF] at hStepSz hsz_vstep hszStep hszOut
  have hsum : (65 * Cae + 60 * Cext + 40 * Cfin + Cleft + Cright + 1000) * N ^ 7 ≤
      (65 * Cae + 60 * Cext + 40 * Cfin + Cleft + Cright + 2000) * N ^ 7 :=
    Nat.mul_le_mul_right _ (by omega)
  have hring : 65 * Cae * N ^ 7 + 60 * Cext * N ^ 7 + 40 * Cfin * N ^ 7 + Cleft * N ^ 7 +
      Cright * N ^ 7 + 1000 * N ^ 7 =
      (65 * Cae + 60 * Cext + 40 * Cfin + Cleft + Cright + 1000) * N ^ 7 := by ring
  have hPV' : (resProofValidFormula n m s hs).size ≤ 60 * N ^ 5 := hPV
  dsimp only [Mv] at hAndSteps_sz
  change proofSize Lout ≤ (65 * Cae + 60 * Cext + 40 * Cfin + Cleft + Cright + 2000) * N ^ 7
  clear * - hsz_vstep hszStep hszOut hL_aelim_le hL_ext_le hLfin_le hszLeft' hszRight'
    hAndSteps_sz hPV' hStepSz hLeftSz hRightSz hN47 hN57 h1N7 hsum hring
  omega

/-- Inductive `Frege` derivation from `resExtBase n m s hs` of all line invariants
`extValid → extSat → extLine t` (`t : Fin s`) in `O((n + m + s + 1) ^ 8)` symbols. -/
private theorem exists_frege_resStep_all :
    ∃ C : ℕ, ∀ (n m s : ℕ) (hs : 0 < s),
      ∃ L, Frege.IsProof (resExtBase n m s hs) L ∧
        (∀ t : Fin s,
          imp (var .extValid) (imp (var .extSat) (var (.extLine t))) ∈ L) ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 8 := by
  obtain ⟨Cstep, hCstep⟩ := exists_frege_resStep_ind
  refine ⟨Cstep, fun n m s hs => ?_⟩
  let N := n + m + s + 1
  let Γ := resExtBase n m s hs
  let inv (t : Fin s) : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hInd : ∀ k (hk : k ≤ s), ∃ L, Frege.IsProof Γ L ∧
      (∀ t : Fin k, inv ⟨t.val, t.isLt.trans_le hk⟩ ∈ L) ∧
      proofSize L ≤ k * (Cstep * N ^ 7) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], .nil, fun t => t.elim0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Lk, hLk, hmLk, hszLk⟩ := ih (Nat.le_of_succ_le hk)
      let Δ := (List.finRange k).map fun a => inv ⟨a.val, a.isLt.trans_le (Nat.le_of_succ_le hk)⟩
      obtain ⟨Step, hStep, hmStep, hszStep⟩ := hCstep hs k hk (Γ ++ Δ)
        (fun χ hχ => List.mem_append_left _ hχ)
        (fun a => List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩))
      obtain ⟨M', hM', hM'_sz, hM'_mem⟩ := frege_cut_symbolSize hStep hLk (fun δ hδ => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hδ
        exact hmLk a)
      refine ⟨M' ++ Lk, hM', fun t => ?_, ?_⟩
      · by_cases hlt : t.val < k
        · exact List.mem_append_right _ (hmLk ⟨t.val, hlt⟩)
        · have heq : t.val = k := by have := t.isLt; omega
          have hfin : (⟨t.val, t.isLt.trans_le hk⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext heq
          rw [hfin]
          exact hM'_mem _ hmStep
      · simp only [proofSize_append, Nat.add_mul, one_mul]
        have hSt' : proofSize Step ≤ Cstep * N ^ 7 := hszStep
        clear * - hM'_sz hSt' hszLk
        omega
  obtain ⟨Ls, hLs, hmLs, hszLs⟩ := hInd s le_rfl
  refine ⟨Ls, hLs, hmLs, ?_⟩
  change proofSize Ls ≤ Cstep * N ^ 8
  calc proofSize Ls ≤ s * (Cstep * N ^ 7) := hszLs
    _ ≤ N * (Cstep * N ^ 7) := Nat.mul_le_mul_right _ (by dsimp only [N]; omega)
    _ = Cstep * N ^ 8 := by ring

/-- Polymorphic `Frege` combiner for the final contradiction of `rfnResolution`: given `Ls`, `Lemp`,
and the three schema instances `Lswap`, `Lend`, `Lunw`, derive `(stepA ∧ empL) → cS → ⊥` in
`proofSize Ls + proofSize Lemp + proofSize Lswap + proofSize Lend + proofSize Lunw + 200*(M+1)`
symbols. -/
private theorem frege_rfn_finish_combine {V : Type*}
    (Γ : List (Formula V)) (eV eS eL stepA empL cS satL : Formula V)
    (Ls Lemp Lswap Lend Lunw : List (Formula V)) (M : ℕ)
    (hLs : Frege.IsProof Γ Ls) (hmLs : imp eV (imp eS eL) ∈ Ls)
    (hLemp : Frege.IsProof Γ Lemp) (hmEmp : imp empL (imp satL ⊥) ∈ Lemp)
    (hLswap : Frege.IsProof Γ Lswap)
    (hmSwap : imp (imp eV (imp eS eL)) (imp (Formula.iff eL satL) (imp eV (imp eS satL))) ∈ Lswap)
    (hLend : Frege.IsProof Γ Lend)
    (hmEnd : imp (Formula.iff eV (.and stepA empL))
      (imp (imp eV (imp eS satL)) (imp (imp empL (imp satL ⊥)) (imp eV (imp eS ⊥)))) ∈ Lend)
    (hLunw : Frege.IsProof Γ Lunw)
    (hmUnw : imp (Formula.iff eV (.and stepA empL))
      (imp (Formula.iff eS cS)
        (imp (imp eV (imp eS ⊥)) (imp (.and stepA empL) (imp cS ⊥)))) ∈ Lunw)
    (hEvΓ : Formula.iff eV (.and stepA empL) ∈ Γ)
    (hEsΓ : Formula.iff eS cS ∈ Γ) (hElΓ : Formula.iff eL satL ∈ Γ)
    (heV : eV.size ≤ M) (heS : eS.size ≤ M) (heL : eL.size ≤ M)
    (hstepA : stepA.size ≤ M) (hempL : empL.size ≤ M) (hcS : cS.size ≤ M)
    (hsatL : satL.size ≤ M) :
    ∃ L : List (Formula V), Frege.IsProof Γ L ∧
      imp (.and stepA empL) (imp cS ⊥) ∈ L ∧
      proofSize L ≤ proofSize Ls + proofSize Lemp + proofSize Lswap + proofSize Lend +
        proofSize Lunw + 200 * (M + 1) := by
  obtain ⟨P1, hP1, hmP1, hsz1⟩ := frege_mp2 hLs hmLs (Frege.IsProof.nil.hyp hElΓ) List.mem_cons_self
    hLswap hmSwap
  obtain ⟨P2, hP2, hmP2, hsz2⟩ := frege_mp3 (Frege.IsProof.nil.hyp hEvΓ) List.mem_cons_self
    hP1 hmP1 hLemp hmEmp hLend hmEnd
  obtain ⟨P3, hP3, hmP3, hsz3⟩ := frege_mp3 (Frege.IsProof.nil.hyp hEvΓ) List.mem_cons_self
    (Frege.IsProof.nil.hyp hEsΓ) List.mem_cons_self hP2 hmP2 hLunw hmUnw
  refine ⟨P3, hP3, hmP3, ?_⟩
  simp only [proofSize_cons, proofSize_nil, Formula.size_iff, Proposition.size]
    at hsz1 hsz2 hsz3
  clear * - hsz1 hsz2 hsz3 heV heS heL hstepA hempL hcS hsatL
  linarith

private theorem frege_schema_rfn_swap :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (a b c d : Formula V) (M : ℕ),
      a.size ≤ M → b.size ≤ M → c.size ≤ M → d.size ≤ M →
      ∃ L, Frege.IsProof Γ L ∧
        imp (imp a (imp b c)) (imp (Formula.iff c d) (imp a (imp b d))) ∈ L ∧
        proofSize L ≤ C * max 1 M := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 4)
    (imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (Formula.iff (var 2) (var 3)) (imp (var 0) (imp (var 1) (var 3)))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  exact ⟨C, fun Γ a b c d M ha hb hc hd => hC Γ ![a, b, c, d] M (forall_fin4_le ha hb hc hd)⟩

private theorem frege_schema_rfn_end :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (a b c d e : Formula V) (M : ℕ),
      a.size ≤ M → b.size ≤ M → c.size ≤ M → d.size ≤ M → e.size ≤ M →
      ∃ L, Frege.IsProof Γ L ∧
        imp (Formula.iff a (.and b c))
          (imp (imp a (imp d e)) (imp (imp c (imp e ⊥)) (imp a (imp d ⊥)))) ∈ L ∧
        proofSize L ≤ C * max 1 M := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 5)
    (imp (Formula.iff (var 0) (.and (var 1) (var 2)))
      (imp (imp (var 0) (imp (var 3) (var 4)))
        (imp (imp (var 2) (imp (var 4) ⊥))
          (imp (var 0) (imp (var 3) ⊥)))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  exact ⟨C, fun Γ a b c d e M ha hb hc hd he =>
    hC Γ ![a, b, c, d, e] M (forall_fin5_le ha hb hc hd he)⟩

private theorem frege_schema_rfn_unw :
    ∃ C : ℕ, ∀ {V : Type*} (Γ : List (Formula V)) (a b c d : Formula V) (M : ℕ),
      a.size ≤ M → b.size ≤ M → c.size ≤ M → d.size ≤ M →
      ∃ L, Frege.IsProof Γ L ∧
        imp (Formula.iff a b) (imp (Formula.iff c d) (imp (imp a (imp c ⊥)) (imp b (imp d ⊥)))) ∈
          L ∧
        proofSize L ≤ C * max 1 M := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 4)
    (imp (Formula.iff (var 0) (var 1))
      (imp (Formula.iff (var 2) (var 3))
        (imp (imp (var 0) (imp (var 2) ⊥)) (imp (var 1) (imp (var 3) ⊥)))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  exact ⟨C, fun Γ a b c d M ha hb hc hd => hC Γ ![a, b, c, d] M (forall_fin4_le ha hb hc hd)⟩

/-- **Explicit polynomial-symbol-size `EF` proof of `RFN(Resolution)`**: for all `n, m` and `s > 0`,
`rfnResolution n m s hs` has a closed `EF` proof of total symbol size `≤ C * (n + m + s + 1) ^ 8`,
using `2 + m + s` fresh extension atoms to keep every inductive line truth invariant of constant
formula size. -/
theorem derivableInSize_rfnResolution :
    ∃ C : ℕ, ∀ (n m s : ℕ) (hs : 0 < s),
      DerivableInSize ([] : List (Formula (ResRFNVar n m s)))
        (rfnResolution n m s hs) (C * (n + m + s + 1) ^ 8) := by
  obtain ⟨Call, hCall⟩ := exists_frege_resStep_all
  obtain ⟨Cemp, hCemp⟩ := exists_frege_resEmptyLine_contra
  obtain ⟨Cend, hCend⟩ := frege_schema_rfn_end
  obtain ⟨Cunw, hCunw⟩ := frege_schema_rfn_unw
  obtain ⟨Cswap, hCswap⟩ := frege_schema_rfn_swap
  refine ⟨Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 500, fun n m s hs => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let Γ := resExtBase n m s hs
  obtain ⟨Ls, hLs, hmLs, hszLs⟩ := hCall n m s hs
  let last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  let satLast := resClauseSatOf (n := n) (m := m) (s := s) (.posLine last) (.negLine last)
  let empLast := resEmptyLineFormula (n := n) (m := m) (s := s) last
  let stepAnd := andList ((List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s)))
  obtain ⟨Lemp, hLemp, hmEmp, hszEmp⟩ := hCemp Γ last
  have hPV := size_resProofValidFormula_le n m s hs
  have hCS := size_resCnfSatFormula_le n m s
  have hSatLast := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine last) (.negLine last)
  have hEmpLast := size_resEmptyLineFormula_le (n := n) (m := m) (s := s) last
  let Mbig := 60 * N ^ 5
  have hN25 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  have hN58 : N ^ 5 ≤ N ^ 8 := Nat.pow_le_pow_right hN1 (by omega)
  have hN38 : N ^ 3 ≤ N ^ 8 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hN15 : N ≤ N ^ 5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ 5)
  have hnN5 : n + 1 ≤ N ^ 5 := (by dsimp only [N]; omega : n + 1 ≤ N).trans hN15
  have hmnN2 : (m + 1) * (n + 1) ≤ N ^ 2 := by dsimp only [N]; nlinarith
  have hstepAnd_sz : stepAnd.size ≤ Mbig := by
    simp only [resProofValidFormula, Proposition.size] at hPV
    dsimp only [stepAnd, Mbig, N]; omega
  have hCS_sz : (resCnfSatFormula n m s).size ≤ Mbig := by
    have h14 : 14 * (m + 1) * (n + 1) ≤ 14 * N ^ 2 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 14 hmnN2
    dsimp only [Mbig]; omega
  have hSat_sz : satLast.size ≤ Mbig := by dsimp only [satLast, Mbig]; omega
  have hEmp_sz : empLast.size ≤ Mbig := by dsimp only [empLast, Mbig]; omega
  have h1M : (1 : ℕ) ≤ Mbig := by dsimp only [Mbig]; omega
  obtain ⟨Lswap, hLswap, hmSwap, hszSwap⟩ := hCswap Γ
    (var .extValid) (var .extSat) (var (.extLine last)) satLast Mbig h1M h1M h1M hSat_sz
  obtain ⟨Lend, hLend, hmEnd, hszEnd⟩ := hCend Γ
    (var .extValid) stepAnd empLast (var .extSat) satLast Mbig h1M hstepAnd_sz hEmp_sz h1M hSat_sz
  obtain ⟨Lunw, hLunw, hmUnw, hszUnw⟩ := hCunw Γ
    (var .extValid) (.and stepAnd empLast) (var .extSat) (resCnfSatFormula n m s) (2 * Mbig + 1)
    (by simp only [Proposition.size]; clear * - h1M; omega)
    (by simp only [Proposition.size]; clear * - hstepAnd_sz hEmp_sz; omega)
    (by simp only [Proposition.size]; clear * - h1M; omega)
    (by clear * - hCS_sz; omega)
  have hEvΓ : Formula.iff (var .extValid) (.and stepAnd empLast) ∈ Γ :=
    List.mem_map.2 ⟨(.extValid, resProofValidFormula n m s hs), List.mem_cons_self, rfl⟩
  have hEsΓ : Formula.iff (var .extSat) (resCnfSatFormula n m s) ∈ Γ :=
    List.mem_map.2 ⟨(.extSat, resCnfSatFormula n m s),
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hElΓ : Formula.iff (var (.extLine last)) satLast ∈ Γ :=
    List.mem_map.2 ⟨(.extLine last, satLast),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨last, List.mem_finRange last, rfl⟩)), rfl⟩
  obtain ⟨Lfin, hLfin, hmFin, hszFin⟩ := frege_rfn_finish_combine Γ
    (var .extValid) (var .extSat) (var (.extLine last)) stepAnd empLast (resCnfSatFormula n m s)
    satLast Ls Lemp Lswap Lend Lunw Mbig hLs (hmLs last) hLemp hmEmp hLswap hmSwap hLend hmEnd
    hLunw hmUnw hEvΓ hEsΓ hElΓ h1M h1M h1M hstepAnd_sz hEmp_sz hCS_sz hSat_sz
  have hExtEF := isProof_resExtBase n m s hs
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Γ := []) (Δ := Γ) (by rw [List.nil_append]; exact hLfin) hExtEF
      (fun χ hχ => hχ)
  refine ⟨M' ++ Γ, hM', hM'_mem _ hmFin, ?_⟩
  have hMbig1 : max 1 Mbig ≤ 65 * N ^ 8 := Nat.max_le.2 ⟨by omega, by dsimp only [Mbig]; omega⟩
  have hMbig2 : max 1 (2 * Mbig + 1) ≤ 195 * N ^ 8 :=
    Nat.max_le.2 ⟨by omega, by dsimp only [Mbig]; omega⟩
  have hLs_le : proofSize Ls ≤ Call * N ^ 8 := hszLs
  have hLemp_le : proofSize Lemp ≤ Cemp * N ^ 8 :=
    hszEmp.trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by dsimp only [N]; omega) 3).trans hN38))
  have hSw_le : proofSize Lswap ≤ 65 * Cswap * N ^ 8 := scale_mul_le hszSwap hMbig1
  have hEn_le : proofSize Lend ≤ 65 * Cend * N ^ 8 := scale_mul_le hszEnd hMbig1
  have hUn_le : proofSize Lunw ≤ 195 * Cunw * N ^ 8 := scale_mul_le hszUnw hMbig2
  have h200_le : 200 * (Mbig + 1) ≤ 13000 * N ^ 8 := by
    dsimp only [Mbig]; clear * - h1N5 hN58; omega
  have hΓ_le : proofSize Γ ≤ 250 * N ^ 8 :=
    (proofSize_resExtBase_le n m s hs).trans (Nat.mul_le_mul_left 250 hN58)
  have hsum : Call * N ^ 8 + Cemp * N ^ 8 + 65 * Cswap * N ^ 8 + 65 * Cend * N ^ 8 +
      195 * Cunw * N ^ 8 + 13000 * N ^ 8 + 250 * N ^ 8 ≤
      (Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 500) * N ^ 8 := by
    generalize N ^ 8 = P
    calc Call * P + Cemp * P + 65 * Cswap * P + 65 * Cend * P +
          195 * Cunw * P + 13000 * P + 250 * P
        = (Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 250) * P := by ring
      _ ≤ _ := Nat.mul_le_mul_right P (by omega)
  simp only [proofSize_append]
  change proofSize M' + proofSize Γ ≤
    (Call + Cemp + 65 * (Cswap + Cend + 3 * Cunw + 200) + 500) * N ^ 8
  clear * - hM'_sz hszFin hLs_le hLemp_le hSw_le hEn_le hUn_le h200_le hΓ_le hsum
  omega

/-! #### Reflection-based `EF` simulation of Resolution -/

/-- Truncate any Resolution refutation (`[] ∈ ls`) so the empty clause is its last (head) line. -/
private theorem exists_isProof_cons_nil {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ ls', φ.IsProof ([] :: ls') ∧ ls'.length + 1 ≤ ls.length := by
  induction h with
  | nil => cases hnil
  | mem hprev hc ih =>
    rcases List.mem_cons.1 hnil with rfl | h'
    · exact ⟨_, hprev.mem hc, le_rfl⟩
    · obtain ⟨ls', h', hlen⟩ := ih h'
      exact ⟨ls', h', by simp only [List.length_cons]; omega⟩
  | resolvent v hprev h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hnil with heq | h'
    · exact ⟨_, heq ▸ hprev.resolvent v h₁ h₂ hv₁ hv₂, le_rfl⟩
    · obtain ⟨ls', h', hlen⟩ := ih h'
      exact ⟨ls', h', by simp only [List.length_cons]; omega⟩

/-- Relabelling along a map injective on all variables of `c₁, c₂` and `v` commutes with
`Clause.resolvent`. -/
private theorem relabel_resolvent_of_injOn {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} {c₁ c₂ : Clause V} {v : V}
    (h₁ : ∀ l ∈ c₁, l.1 ≠ v → f l.1 ≠ f v)
    (h₂ : ∀ l ∈ c₂, l.1 ≠ v → f l.1 ≠ f v) :
    (c₁.resolvent c₂ v).relabel f = (c₁.relabel f).resolvent (c₂.relabel f) (f v) := by
  have hfilt : ∀ (c : Clause V) (b : Bool),
      (∀ l ∈ c, l.1 ≠ v → f l.1 ≠ f v) →
      (c.filter (· ≠ (v, b))).map (Prod.map f id) =
        (c.map (Prod.map f id)).filter (· ≠ (f v, b)) := by
    intro c b hc
    induction c with
    | nil => rfl
    | cons l cs ih =>
      have hih := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have hiff : (l ≠ (v, b)) ↔ (Prod.map f id l ≠ (f v, b)) := by
        rcases l with ⟨u, a⟩
        simp only [Prod.map, id_eq, ne_eq, Prod.mk.injEq]
        constructor
        · intro h ⟨hfu, ha⟩
          by_cases hu : u = v
          · exact h ⟨hu, ha⟩
          · exact hc (u, a) List.mem_cons_self hu hfu
        · intro h ⟨hu, ha⟩
          exact h ⟨congrArg f hu, ha⟩
      by_cases hl : l ≠ (v, b)
      · have hl' : Prod.map f id l ≠ (f v, b) := hiff.1 hl
        simp only [List.filter_cons, List.map_cons, decide_eq_true hl, decide_eq_true hl',
          ↓reduceIte, hih]
      · have hl' : ¬ (Prod.map f id l ≠ (f v, b)) := fun h => hl (hiff.2 h)
        simp only [List.filter_cons, List.map_cons, decide_eq_false hl, decide_eq_false hl',
          Bool.false_eq_true, ↓reduceIte, hih]
  simp only [Clause.resolvent, Clause.relabel, List.map_append]
  rw [hfilt c₁ true h₁, hfilt c₂ false h₂]

/-- Compaction (`φ.compact = φ.relabel φ.vars.idxOf`) preserves Resolution proofs. -/
private theorem isProof_compact {φ : CNF ℕ} {ls : List (Clause ℕ)} (h : φ.IsProof ls) :
    φ.compact.IsProof (ls.map (Clause.relabel φ.vars.idxOf)) := by
  have hinj : ∀ u v, u ∈ φ.vars → v ∈ φ.vars → φ.vars.idxOf u = φ.vars.idxOf v → u = v := by
    intro u v hu hv heq
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    rw [← h1, ← h2]
    congr 1
  induction h with
  | nil => exact .nil
  | mem hprev hc ih =>
    exact ih.mem (List.mem_map_of_mem hc)
  | @resolvent ls₀ c₁ c₂ v hprev h₁ h₂ hv₁ hv₂ ih =>
    have hv_mem : v ∈ φ.vars := hprev.fst_mem_vars h₁ hv₁
    have hres := relabel_resolvent_of_injOn (f := φ.vars.idxOf) (c₁ := c₁) (c₂ := c₂) (v := v)
      (fun l hl hne heq => hne (hinj l.1 v (hprev.fst_mem_vars h₁ hl) hv_mem heq))
      (fun l hl hne heq => hne (hinj l.1 v (hprev.fst_mem_vars h₂ hl) hv_mem heq))
    rw [List.map_cons, hres]
    exact ih.resolvent (φ.vars.idxOf v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (List.mem_map.2 ⟨(v, true), hv₁, rfl⟩) (List.mem_map.2 ⟨(v, false), hv₂, rfl⟩)

/-- Every line `k` of the forward reversal `ls.reverse` of a Resolution proof `φ.IsProof ls` is
either an input clause of `φ` or the resolvent of two strictly earlier lines `a, b < k`. -/
private theorem forward_step_of_isProof {φ : CNF ℕ} {ls : List (Clause ℕ)} (h : φ.IsProof ls) :
    ∀ k (hk : k < ls.reverse.length),
      ls.reverse[k] ∈ φ ∨
      ∃ (a b : ℕ) (ha : a < k) (hb : b < k) (v : ℕ),
        (v, true) ∈ ls.reverse[a]'(ha.trans hk) ∧
        (v, false) ∈ ls.reverse[b]'(hb.trans hk) ∧
        ls.reverse[k] = (ls.reverse[a]'(ha.trans hk)).resolvent
          (ls.reverse[b]'(hb.trans hk)) v := by
  induction h with
  | nil => intro k hk; simp at hk
  | @mem ls₀ c hprev hc ih =>
    intro k hk
    revert hk
    rw [List.reverse_cons]
    intro hk
    by_cases hlt : k < ls₀.reverse.length
    · rw [List.getElem_append_left hlt]
      rcases ih k hlt with hmem | ⟨a, b, ha, hb, v, hv₁, hv₂, hres⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨a, b, ha, hb, v, ?_, ?_, ?_⟩
        · simpa only [List.getElem_append_left (ha.trans hlt)] using hv₁
        · simpa only [List.getElem_append_left (hb.trans hlt)] using hv₂
        · simpa only [List.getElem_append_left (ha.trans hlt),
            List.getElem_append_left (hb.trans hlt)] using hres
    · have hkeq : k = ls₀.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      subst hkeq
      simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        using Or.inl hc
  | @resolvent ls₀ c₁ c₂ v hprev h₁ h₂ hv₁ hv₂ ih =>
    intro k hk
    revert hk
    rw [List.reverse_cons]
    intro hk
    by_cases hlt : k < ls₀.reverse.length
    · rw [List.getElem_append_left hlt]
      rcases ih k hlt with hmem | ⟨a, b, ha, hb, w, hw₁, hw₂, hres⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨a, b, ha, hb, w, ?_, ?_, ?_⟩
        · simpa only [List.getElem_append_left (ha.trans hlt)] using hw₁
        · simpa only [List.getElem_append_left (hb.trans hlt)] using hw₂
        · simpa only [List.getElem_append_left (ha.trans hlt),
            List.getElem_append_left (hb.trans hlt)] using hres
    · have hkeq : k = ls₀.reverse.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      subst hkeq
      obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₁)
      obtain ⟨b, hb, hb_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₂)
      refine Or.inr ⟨a, b, ha, hb, v, ?_, ?_, ?_⟩
      · simpa only [List.getElem_append_left ha, ha_eq] using hv₁
      · simpa only [List.getElem_append_left hb, hb_eq] using hv₂
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.getElem_append_left ha, List.getElem_append_left hb, ha_eq, hb_eq]

/-- Under the literal-bit encoding of a valid Resolution refutation `φ.IsProof ([] :: ls')` on
variables `< n`, `resProofValidFormula n m s hs` evaluates to `true`. -/
private theorem eval_resProofValidFormula_of_isProof {n m : ℕ} {φ : CNF ℕ} {ls' : List (Clause ℕ)}
    (hlen : φ.length = m) (hvars : ∀ v ∈ φ.vars, v < n) (hpf : φ.IsProof ([] :: ls')) :
    let fwd := ([] :: ls').reverse
    let s := fwd.length
    have hs : 0 < s := by simp [s, fwd]
    let α₀ : ResRFNVar n m s → Bool := fun
      | .posInit j i => decide ((i.val, true) ∈ φ.getD j.val [])
      | .negInit j i => decide ((i.val, false) ∈ φ.getD j.val [])
      | .posLine t i => decide ((i.val, true) ∈ fwd.getD t.val [])
      | .negLine t i => decide ((i.val, false) ∈ fwd.getD t.val [])
      | _ => false
    (resProofValidFormula n m s hs).eval α₀ = true := by
  intro fwd s hs α₀
  have hgetD_fwd : ∀ t : Fin s, fwd.getD t.val [] = fwd[t.val]'t.isLt := fun t => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt]; rfl
  have hgetD_φ : ∀ j : Fin m, φ.getD j.val [] = φ[j.val]'(hlen ▸ j.isLt) := fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ j.isLt)]; rfl
  simp only [resProofValidFormula, Proposition.eval_and_bool, Bool.and_eq_true, eval_andList,
    List.all_eq_true, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun t => ?_, ?_⟩
  · simp only [resStepValidFormula, Proposition.eval_or_bool, Bool.or_eq_true, eval_orList,
      List.any_eq_true, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
    rcases forward_step_of_isProof hpf t.val t.isLt with
      hmem | ⟨a, b, ha, hb, v, hv₁, hv₂, hres⟩
    · left
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨_, ⟨⟨j, hlen ▸ hj⟩, rfl⟩, ?_⟩
      simp only [resSameClause, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
        true_and, forall_exists_index, forall_apply_eq_imp_iff, Proposition.eval_and_bool,
        Proposition.eval_imp_bool, Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', α₀, hgetD_φ, hgetD_fwd, hj_eq]
      intro i
      constructor
      · by_cases h : (i.val, true) ∈ fwd[t.val]
        · exact Or.inr (decide_eq_true h)
        · exact Or.inl (decide_eq_false h)
      · by_cases h : (i.val, false) ∈ fwd[t.val]
        · exact Or.inr (decide_eq_true h)
        · exact Or.inl (decide_eq_false h)
    · right
      have hv_lt : v < n := hvars v (hpf.fst_mem_vars (List.mem_reverse.1 (List.getElem_mem _)) hv₁)
      refine ⟨_, ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨v, hv_lt⟩, rfl⟩, ?_⟩
      simp only [resIsResolventOf, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
        true_and, forall_exists_index, forall_apply_eq_imp_iff]
      intro i
      have hsubA : ∀ l ∈ fwd[a]'(ha.trans t.isLt), l ≠ (v, true) → l ∈ fwd[t.val] := fun l hl hne =>
        hres ▸ Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩)
      have hsubB : ∀ l ∈ fwd[b]'(hb.trans t.isLt), l ≠ (v, false) → l ∈ fwd[t.val] :=
        fun l hl hne => hres ▸ Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩)
      have hmem_or : ∀ {src : Clause ℕ} {l : Literal ℕ}, (l ∈ src → l ∈ fwd[t.val]) →
          decide (l ∈ src) = false ∨ decide (l ∈ fwd[t.val]) = true := by
        intro src l hsub
        by_cases h : l ∈ src
        · exact Or.inr (decide_eq_true (hsub h))
        · exact Or.inl (decide_eq_false h)
      by_cases hiv : i = ⟨v, hv_lt⟩
      · subst hiv
        simp only [↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
          Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', α₀,
          hgetD_fwd]
        exact ⟨hmem_or fun h => hsubA _ h (by simp), hmem_or fun h => hsubB _ h (by simp)⟩
      · have hne : i.val ≠ v := fun h => hiv (Fin.ext h)
        simp only [hiv, ↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
          Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', α₀,
          hgetD_fwd]
        exact ⟨⟨hmem_or fun h => hsubA _ h fun he => hne (Prod.mk.inj he).1,
            hmem_or fun h => hsubA _ h fun he => hne (Prod.mk.inj he).1⟩,
          ⟨hmem_or fun h => hsubB _ h fun he => hne (Prod.mk.inj he).1,
            hmem_or fun h => hsubB _ h fun he => hne (Prod.mk.inj he).1⟩⟩
  · have hlast : fwd[s - 1]'(Nat.sub_lt hs Nat.one_pos) = [] := by
      have hlen_eq : s - 1 = ls'.reverse.length := by simp [s, fwd]
      simp only [fwd, List.reverse_cons, hlen_eq, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero]
    simp only [resEmptyLineFormula, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, Proposition.eval_and_bool,
      Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
      Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_false, Bool.not_eq_true',
      α₀, hgetD_fwd]
    intro i
    rw [hlast]
    simp

/-! #### Formula-to-De-Morgan-Circuit Compiler and `Frege` Wire-Extension Equivalence -/

/-- Cast a wire from a `g₁`-gate namespace into a `g₂`-gate namespace (`g₁ ≤ g₂`). -/
@[expose] def wireCastLE {N g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : Wire N g₁ → Wire N g₂
  | .input i => .input i
  | .gate j => .gate ⟨j.val, j.isLt.trans_le h⟩

private theorem wireCastLE_eq_id {N g : ℕ} (h : g ≤ g) (u : Wire N g) : wireCastLE h u = u := by
  cases u <;> rfl

private theorem wireCastLE_refl {N g : ℕ} (u : Wire N g) : wireCastLE le_rfl u = u :=
  wireCastLE_eq_id le_rfl u

private theorem wireCastLE_trans {N g₁ g₂ g₃ : ℕ} (h₁ : g₁ ≤ g₂) (h₂ : g₂ ≤ g₃) (u : Wire N g₁) :
    wireCastLE h₂ (wireCastLE h₁ u) = wireCastLE (h₁.trans h₂) u := by
  cases u <;> rfl

private theorem wireCastSucc_comp_castLE {N g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (u : Wire N g₁) :
    (wireCastLE h u).castSucc = wireCastLE (Nat.le_succ_of_le h) u := by
  cases u <;> rfl

/-- `ProgramExtends p q h` asserts that `q` is obtained from `p` strictly by appending gates. -/
private inductive ProgramExtends {N : ℕ} :
    ∀ {g g' : ℕ}, Program Boolean.signature N g → Program Boolean.signature N g' → g ≤ g' → Prop
  | refl {g} (p : Program Boolean.signature N g) : ProgramExtends p p le_rfl
  | step {g g'} {p : Program Boolean.signature N g} {q : Program Boolean.signature N g'}
      {h : g ≤ g'} (hex : ProgramExtends p q h) (line : Line Boolean.signature N g') :
      ProgramExtends p (q.gate line) (Nat.le_succ_of_le h)

private theorem ProgramExtends.trans {N g₁ g₂ g₃ : ℕ} {p : Program Boolean.signature N g₁}
    {q : Program Boolean.signature N g₂} {r : Program Boolean.signature N g₃}
    {h₁ : g₁ ≤ g₂} {h₂ : g₂ ≤ g₃} (e₁ : ProgramExtends p q h₁) (e₂ : ProgramExtends q r h₂) :
    ProgramExtends p r (h₁.trans h₂) := by
  revert e₁
  induction e₂ with
  | refl _ => exact fun e₁ => e₁
  | step _ line ih => exact fun e₁ => .step (ih e₁) line

private theorem ProgramExtends.trace_eq {N g₁ g₂ : ℕ} {p : Program Boolean.signature N g₁}
    {q : Program Boolean.signature N g₂} {h : g₁ ≤ g₂} (hex : ProgramExtends p q h)
    (x : BitString N) (u : Wire N g₁) :
    q.trace Boolean.interpretation x (wireCastLE h u) = p.trace Boolean.interpretation x u := by
  induction hex with
  | refl _ => rw [wireCastLE_refl]
  | step hex' line ih =>
    rename_i h'
    rw [← wireCastSucc_comp_castLE h' u, Program.trace_gate_castSucc, ih]

private theorem ProgramExtends.mem_circuitExtLines {V : Type*} {N g₁ g₂ : ℕ}
    {p : Program Boolean.signature N g₁} {q : Program Boolean.signature N g₂} {h : g₁ ≤ g₂}
    (hex : ProgramExtends p q h) (w : Wire N g₂ → V) {χ : Formula V}
    (hχ : χ ∈ circuitExtLines (w ∘ wireCastLE h) p) :
    χ ∈ circuitExtLines w q := by
  induction hex with
  | refl _ =>
    have hw : w ∘ wireCastLE le_rfl = w := funext fun u => congrArg w (wireCastLE_refl u)
    rwa [hw] at hχ
  | step hex' line ih =>
    rename_i h'
    rw [circuitExtLines_gate]
    refine List.mem_cons_of_mem _ (ih (w ∘ Wire.castSucc) ?_)
    have hw : (w ∘ Wire.castSucc) ∘ wireCastLE h' =
        w ∘ wireCastLE (Nat.le_succ_of_le h') := by
      funext u
      change w (wireCastLE h' u).castSucc = _
      rw [wireCastSucc_comp_castLE]
      rfl
    rwa [hw]

/-- Output of compiling a formula onto an existing `g`-gate De Morgan straight-line program. -/
structure CompiledProgram (N g : ℕ) : Type where
  /-- New gate count `size ≥ g`. -/
  size : ℕ
  /-- Monotonicity of gate count. -/
  le_size : g ≤ size
  /-- Extended De Morgan straight-line program. -/
  program : Program Boolean.signature N size
  /-- Output wire computing the compiled formula. -/
  out : Wire N size

/-- Compile `ψ : Formula (Fin N)` onto an existing `g`-gate De Morgan program `p` by appending at
most `2 * ψ.size` gates. -/
@[expose] def compileFormulaStep {N : ℕ} :
    {g : ℕ} → Program Boolean.signature N g → Formula (Fin N) → CompiledProgram N g
  | g, p, .atom i => ⟨g, le_rfl, p, .input i⟩
  | g, p, .falsum =>
    ⟨g + 1, Nat.le_succ g, p.gate ⟨.const false, Fin.elim0⟩, .gate (Fin.last g)⟩
  | _, p, .and A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := wireCastLE rB.le_size rA.out
    ⟨rB.size + 1, Nat.le_succ_of_le (rA.le_size.trans rB.le_size),
      rB.program.gate ⟨.and, ![outA, rB.out]⟩, .gate (Fin.last rB.size)⟩
  | _, p, .or A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := wireCastLE rB.le_size rA.out
    ⟨rB.size + 1, Nat.le_succ_of_le (rA.le_size.trans rB.le_size),
      rB.program.gate ⟨.or, ![outA, rB.out]⟩, .gate (Fin.last rB.size)⟩
  | _, p, .imp A B =>
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA := wireCastLE rB.le_size rA.out
    let p1 := rB.program.gate ⟨.not, ![outA]⟩
    let p2 := p1.gate ⟨.or, ![.gate (Fin.last rB.size), rB.out.castSucc]⟩
    ⟨rB.size + 2, Nat.le_succ_of_le (Nat.le_succ_of_le (rA.le_size.trans rB.le_size)),
      p2, .gate (Fin.last (rB.size + 1))⟩

/-- Compile a propositional formula `ψ : Formula (Fin N)` into a De Morgan circuit. -/
@[expose] def compileFormula {N : ℕ} (ψ : Formula (Fin N)) : Circuit Boolean.signature N 1 :=
  let r := compileFormulaStep (.empty : Program Boolean.signature N 0) ψ
  ⟨r.program, ![r.out]⟩

/-- Constant-`false` 1-gate De Morgan circuit. -/
@[expose] def constFalseCircuit (N : ℕ) : Circuit Boolean.signature N 1 :=
  ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, ![.gate ⟨0, Nat.zero_lt_one⟩]⟩

/-- Constant-`true` 1-gate De Morgan circuit. -/
@[expose] def constTrueCircuit (N : ℕ) : Circuit Boolean.signature N 1 :=
  ⟨Program.empty.gate ⟨.const true, Fin.elim0⟩, ![.gate ⟨0, Nat.zero_lt_one⟩]⟩

private theorem compileFormulaStep_spec {N : ℕ} (ψ : Formula (Fin N)) :
    ∀ {g : ℕ} (p : Program Boolean.signature N g),
      ProgramExtends p (compileFormulaStep p ψ).program (compileFormulaStep p ψ).le_size ∧
      (compileFormulaStep p ψ).size ≤ g + 2 * ψ.size ∧
      ∀ x : BitString N,
        (compileFormulaStep p ψ).program.trace Boolean.interpretation x
          (compileFormulaStep p ψ).out = ψ.eval x := by
  have hbin : ∀ (isOr : Bool) {g : ℕ} (p : Program Boolean.signature N g) (A B : Formula (Fin N)),
      ProgramExtends p (compileFormulaStep p A).program (compileFormulaStep p A).le_size →
      (∀ x, (compileFormulaStep p A).program.trace Boolean.interpretation x
        (compileFormulaStep p A).out = A.eval x) →
      ProgramExtends (compileFormulaStep p A).program
        (compileFormulaStep (compileFormulaStep p A).program B).program
        (compileFormulaStep (compileFormulaStep p A).program B).le_size →
      (∀ x, (compileFormulaStep (compileFormulaStep p A).program B).program.trace
        Boolean.interpretation x
        (compileFormulaStep (compileFormulaStep p A).program B).out = B.eval x) →
      ∀ x,
        let F := match isOr with | true => Proposition.or A B | false => Proposition.and A B
        (compileFormulaStep p F).program.trace Boolean.interpretation x
          (compileFormulaStep p F).out = F.eval x := by
    intro isOr g p A B _ hevA hexB hevB x
    have h0 : (compileFormulaStep (compileFormulaStep p A).program B).program.trace
        Boolean.interpretation x
        (wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out) = A.eval x := by rw [hexB.trace_eq, hevA]
    cases isOr
    · simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
        Proposition.eval_and_bool, Matrix.cons_val_zero, Matrix.cons_val_one, h0, hevB x]
    · simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
        Proposition.eval_or_bool, Matrix.cons_val_zero, Matrix.cons_val_one, h0, hevB x]
  induction ψ with
  | atom i =>
    intro g p
    exact ⟨.refl p, by simp [compileFormulaStep, Proposition.size], fun _ => rfl⟩
  | falsum =>
    intro g p
    refine ⟨.step (.refl p) _, by simp [compileFormulaStep, Proposition.size], fun x => ?_⟩
    simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
      Proposition.eval_falsum_bool]
  | and A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    exact ⟨.step (hexA.trans hexB) _, by simp only [compileFormulaStep, Proposition.size]; omega,
      hbin false p A B hexA hevA hexB hevB⟩
  | or A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    exact ⟨.step (hexA.trans hexB) _, by simp only [compileFormulaStep, Proposition.size]; omega,
      hbin true p A B hexA hevA hexB hevB⟩
  | imp A B ihA ihB =>
    intro g p
    obtain ⟨hexA, hszA, hevA⟩ := ihA p
    obtain ⟨hexB, hszB, hevB⟩ := ihB (compileFormulaStep p A).program
    refine ⟨.step (.step (hexA.trans hexB) _) _,
      by simp only [compileFormulaStep, Proposition.size]; omega, fun x => ?_⟩
    have h0 : (compileFormulaStep (compileFormulaStep p A).program B).program.trace
        Boolean.interpretation x
        (wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out) = A.eval x := by rw [hexB.trace_eq, hevA]
    have h1 : ((compileFormulaStep (compileFormulaStep p A).program B).program.gate
        ⟨.not, ![wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out]⟩).trace
        Boolean.interpretation x
        (compileFormulaStep (compileFormulaStep p A).program B).out.castSucc = B.eval x := by
      rw [Program.trace_gate_castSucc, hevB]
    have hnot : ((compileFormulaStep (compileFormulaStep p A).program B).program.gate
        ⟨.not, ![wireCastLE (compileFormulaStep (compileFormulaStep p A).program B).le_size
          (compileFormulaStep p A).out]⟩).trace
        Boolean.interpretation x (.gate (Fin.last _)) = !(A.eval x) := by
      simp only [Program.trace_gate_last, Boolean.interpretation, Matrix.cons_val_zero, h0]
    simp only [compileFormulaStep, Program.trace_gate_last, Boolean.interpretation,
      Proposition.eval_imp_bool, Matrix.cons_val_zero, Matrix.cons_val_one, hnot, h1]

private theorem size_compileFormula_le {N : ℕ} (ψ : Formula (Fin N)) :
    (compileFormula ψ).size ≤ 2 * ψ.size := by
  obtain ⟨-, hsz, -⟩ := compileFormulaStep_spec ψ (.empty : Program Boolean.signature N 0)
  simpa [compileFormula] using hsz

/-- Semantic correctness of `compileFormula`: evaluating the compiled De Morgan circuit on any
input `x : BitString N` equals `ψ.eval x`. -/
theorem eval_compileFormula {N : ℕ} (ψ : Formula (Fin N)) (x : BitString N) :
    (compileFormula ψ).eval Boolean.interpretation x 0 = ψ.eval x := by
  obtain ⟨-, -, hev⟩ := compileFormulaStep_spec ψ (.empty : Program Boolean.signature N 0)
  simpa [compileFormula, Circuit.eval, Circuit.trace] using hev x

/-! ##### Bounded-size `Frege` proofs for constant-size two-variable tautologies -/

private theorem frege_schema_subst_atom_eq (b : Bool) :
    ∃ C : ℕ, ∀ {V : Type*} (a : V),
      ∃ L, Frege.IsProof [] L ∧
        imp (if b then var a else Proposition.neg (var a))
          (Formula.iff (var a) (boolConst b)) ∈ L ∧
        proofSize L ≤ C := by
  cases b with
  | false =>
    obtain ⟨C, hC⟩ := frege_schema_size (k := 1)
      (imp (Proposition.neg (var 0)) (Formula.iff (var 0) (boolConst false)))
      (fun σ => by
        simp only [Formula.iff, Proposition.neg, boolConst, Bot.bot, Proposition.eval_imp_bool,
          Proposition.eval_and_bool, Proposition.eval_atom_bool]
        cases σ 0 <;> rfl)
    refine ⟨C, fun a => ?_⟩
    obtain ⟨L, hL, hm, hsz⟩ := hC [] ![var a] 1 (fun i => by fin_cases i; rfl)
    exact ⟨L, hL, hm, by simpa using hsz⟩
  | true =>
    obtain ⟨C, hC⟩ := frege_schema_size (k := 1)
      (imp (var 0) (Formula.iff (var 0) (boolConst true)))
      (fun σ => by
        simp only [Formula.iff, boolConst, Top.top, Proposition.verum, Bot.bot,
          Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool]
        cases σ 0 <;> rfl)
    refine ⟨C, fun a => ?_⟩
    obtain ⟨L, hL, hm, hsz⟩ := hC [] ![var a] 1 (fun i => by fin_cases i; rfl)
    exact ⟨L, hL, hm, by simpa using hsz⟩

private theorem frege_schema_subst_cong_bin :
    ∃ C : ℕ, ∀ {V : Type*} (lit A A' B B' : Formula V) (M : ℕ),
      lit.size ≤ M → A.size ≤ M → A'.size ≤ M → B.size ≤ M → B'.size ≤ M →
      (∃ L, Frege.IsProof [] L ∧
        imp (imp lit (Formula.iff A A')) (imp (imp lit (Formula.iff B B'))
          (imp lit (Formula.iff (.and A B) (.and A' B')))) ∈ L ∧ proofSize L ≤ C * (M + 1)) ∧
      (∃ L, Frege.IsProof [] L ∧
        imp (imp lit (Formula.iff A A')) (imp (imp lit (Formula.iff B B'))
          (imp lit (Formula.iff (.or A B) (.or A' B')))) ∈ L ∧ proofSize L ≤ C * (M + 1)) ∧
      (∃ L, Frege.IsProof [] L ∧
        imp (imp lit (Formula.iff A A')) (imp (imp lit (Formula.iff B B'))
          (imp lit (Formula.iff (imp A B) (imp A' B')))) ∈ L ∧ proofSize L ≤ C * (M + 1)) := by
  obtain ⟨C1, hC1⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (var 0) (Formula.iff (.and (var 1) (var 3)) (.and (var 2) (var 4))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨C2, hC2⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (var 0) (Formula.iff (.or (var 1) (var 3)) (.or (var 2) (var 4))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_or_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨C3, hC3⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (var 0) (Formula.iff (imp (var 1) (var 3)) (imp (var 2) (var 4))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  refine ⟨C1 + C2 + C3, fun lit A A' B B' M h0 h1 h2 h3 h4 => ?_⟩
  have hmax : max 1 M ≤ M + 1 := Nat.max_le.2 ⟨by omega, by omega⟩
  have hbound : ∀ i : Fin 5, (![lit, A, A', B, B'] i).size ≤ M := fun i => by
    fin_cases i <;> assumption
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hC1 [] ![lit, A, A', B, B'] M hbound
  obtain ⟨L2, hL2, hm2, hsz2⟩ := hC2 [] ![lit, A, A', B, B'] M hbound
  obtain ⟨L3, hL3, hm3, hsz3⟩ := hC3 [] ![lit, A, A', B, B'] M hbound
  refine ⟨⟨L1, hL1, hm1, hsz1.trans (Nat.mul_le_mul (by omega) hmax)⟩,
    ⟨L2, hL2, hm2, hsz2.trans (Nat.mul_le_mul (by omega) hmax)⟩,
    ⟨L3, hL3, hm3, hsz3.trans (Nat.mul_le_mul (by omega) hmax)⟩⟩

private theorem exists_frege_iff_subst_one :
    ∃ C : ℕ, ∀ {V : Type*} [DecidableEq V] (ψ : Formula V) (a : V) (b : Bool),
      ∃ L, Frege.IsProof [] L ∧
        imp (if b then var a else Proposition.neg (var a))
          (Formula.iff ψ (ψ.subst fun x => if x = a then boolConst b else var x)) ∈ L ∧
        proofSize L ≤ C * (ψ.size + 1) ^ 2 := by
  obtain ⟨Ct, hCt⟩ := frege_schema_subst_atom_eq true
  obtain ⟨Cf, hCf⟩ := frege_schema_subst_atom_eq false
  obtain ⟨Cref, hCref⟩ := frege_schema_size (k := 2)
    (imp (var 0) (Formula.iff (var 1) (var 1)))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  obtain ⟨Cbin, hCbin⟩ := frege_schema_subst_cong_bin
  let C0 := Ct + Cf + 4 * Cref + 4 * Cbin + 200
  refine ⟨C0, fun {V} _ ψ a b => ?_⟩
  let lit : Formula V := if b then var a else Proposition.neg (var a)
  let σ : V → Formula V := fun x => if x = a then boolConst b else var x
  have hlit_sz : lit.size ≤ 3 := by
    cases b <;> simp [lit, Proposition.neg, Bot.bot, Proposition.size]
  have hσ3 : ∀ x, (σ x).size ≤ 3 := fun x => by
    dsimp only [σ]; split_ifs
    · exact size_boolConst_le b
    · simp [Proposition.size]
  have hsub_sz : ∀ χ : Formula V, (χ.subst σ).size ≤ 3 * χ.size := fun χ => by
    have h := size_subst_le hσ3 χ
    have hmax : max 1 3 = 3 := rfl
    rw [hmax] at h; omega
  have hstep : ∀ (A B opAB opAB' : Formula V) (LA LB LS : List (Formula V)),
      Frege.IsProof [] LA → imp lit (Formula.iff A (A.subst σ)) ∈ LA →
      Frege.IsProof [] LB → imp lit (Formula.iff B (B.subst σ)) ∈ LB →
      Frege.IsProof [] LS →
      imp (imp lit (Formula.iff A (A.subst σ)))
        (imp (imp lit (Formula.iff B (B.subst σ))) (imp lit (Formula.iff opAB opAB'))) ∈ LS →
      ∃ L, Frege.IsProof [] L ∧ imp lit (Formula.iff opAB opAB') ∈ L ∧
        proofSize L ≤ proofSize LA + proofSize LB + proofSize LS +
          4 * lit.size + 4 * B.size + 4 * (B.subst σ).size +
          4 * opAB.size + 4 * opAB'.size + 30 := by
    intro A B opAB opAB' LA LB LS hLA hmA hLB hmB hLS hmS
    obtain ⟨L, hL, hm, hsz⟩ := frege_mp2 hLA hmA hLB hmB hLS hmS
    exact ⟨L, hL, hm, by simp only [Proposition.size, Formula.size_iff] at hsz; omega⟩
  have hbin : ∀ {A B : Formula V} (op : Formula V → Formula V → Formula V),
      (∀ X Y, (op X Y).size = X.size + Y.size + 1) →
      (∃ L, Frege.IsProof [] L ∧ imp lit (Formula.iff A (A.subst σ)) ∈ L ∧
        proofSize L ≤ C0 * A.size * (A.size + 1)) →
      (∃ L, Frege.IsProof [] L ∧ imp lit (Formula.iff B (B.subst σ)) ∈ L ∧
        proofSize L ≤ C0 * B.size * (B.size + 1)) →
      (∃ LS, Frege.IsProof [] LS ∧
        imp (imp lit (Formula.iff A (A.subst σ)))
          (imp (imp lit (Formula.iff B (B.subst σ)))
            (imp lit (Formula.iff (op A B) (op (A.subst σ) (B.subst σ))))) ∈ LS ∧
        proofSize LS ≤ Cbin * (3 * (A.size + B.size + 1) + 1)) →
      ∃ L, Frege.IsProof [] L ∧
        imp lit (Formula.iff (op A B) (op (A.subst σ) (B.subst σ))) ∈ L ∧
        proofSize L ≤ C0 * (op A B).size * ((op A B).size + 1) := by
    intro A B op hop ihA ihB hS
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB
    obtain ⟨LS, hLS, hmS, hszS⟩ := hS
    let K := A.size + B.size + 2
    obtain ⟨L, hL, hm, hszL⟩ := hstep A B (op A B) (op (A.subst σ) (B.subst σ))
      LA LB LS hLA hmA hLB hmB hLS hmS
    refine ⟨L, hL, hm, ?_⟩
    have hA_sub := hsub_sz A
    have hB_sub := hsub_sz B
    have h1 : proofSize LA ≤ C0 * A.size * K :=
      hszA.trans (Nat.mul_le_mul_left _ (by dsimp only [K]; omega))
    have h2 : proofSize LB ≤ C0 * B.size * K :=
      hszB.trans (Nat.mul_le_mul_left _ (by dsimp only [K]; omega))
    have h3 : proofSize LS ≤ 4 * Cbin * K :=
      hszS.trans (by
        have : 3 * (A.size + B.size + 1) + 1 ≤ 4 * K := by dsimp only [K]; omega
        exact (Nat.mul_le_mul_left Cbin this).trans (by ring_nf; exact le_rfl))
    have h4 : 4 * lit.size + 4 * B.size + 4 * (B.subst σ).size + 4 * (op A B).size +
        4 * (op (A.subst σ) (B.subst σ)).size + 30 ≤ 100 * K := by
      rw [hop, hop]; dsimp only [K]; omega
    have h5 : C0 * A.size * K + C0 * B.size * K + (4 * Cbin * K + 100 * K) ≤
        C0 * (A.size + B.size + 1) * K := by
      have hC : 4 * Cbin + 100 ≤ C0 := by dsimp only [C0]; omega
      have heq1 : C0 * A.size * K + C0 * B.size * K + C0 * K =
          C0 * (A.size + B.size + 1) * K := by ring
      have heq2 : 4 * Cbin * K + 100 * K = (4 * Cbin + 100) * K := by ring
      have hle := Nat.mul_le_mul_right K hC
      omega
    have hgoal : C0 * (A.size + B.size + 1) * K = C0 * (op A B).size * ((op A B).size + 1) := by
      rw [hop]
    rw [← hgoal]
    clear * - hszL h1 h2 h3 h4 h5
    omega
  have hmain : ∀ χ : Formula V,
      ∃ L, Frege.IsProof [] L ∧ imp lit (Formula.iff χ (χ.subst σ)) ∈ L ∧
        proofSize L ≤ C0 * χ.size * (χ.size + 1) := by
    intro χ
    induction χ with
    | atom x =>
      by_cases hx : x = a
      · subst hx
        have hsubst : (var x).subst σ = boolConst b := by simp [σ, Proposition.subst]
        rw [hsubst]
        cases b with
        | false =>
          obtain ⟨L, hL, hm, hsz⟩ := hCf x
          refine ⟨L, hL, hm, hsz.trans ?_⟩
          simp only [Proposition.size, mul_one]; dsimp only [C0]; omega
        | true =>
          obtain ⟨L, hL, hm, hsz⟩ := hCt x
          refine ⟨L, hL, hm, hsz.trans ?_⟩
          simp only [Proposition.size, mul_one]; dsimp only [C0]; omega
      · have hsubst : (var x).subst σ = var x := by simp [σ, hx, Proposition.subst]
        rw [hsubst]
        obtain ⟨L, hL, hm, hsz⟩ := hCref [] ![lit, var x] 3 (fun i => by
          fin_cases i
          · exact hlit_sz
          · simp [Proposition.size])
        have hmax : max 1 3 = 3 := rfl
        rw [hmax] at hsz
        refine ⟨L, hL, hm, hsz.trans ?_⟩
        simp only [Proposition.size, mul_one]; dsimp only [C0]; omega
    | falsum =>
      obtain ⟨L, hL, hm, hsz⟩ := hCref [] ![lit, ⊥] 3 (fun i => by
        fin_cases i
        · exact hlit_sz
        · simp [Bot.bot, Proposition.size])
      have hmax : max 1 3 = 3 := rfl
      rw [hmax] at hsz
      refine ⟨L, hL, hm, hsz.trans ?_⟩
      simp only [Proposition.size, mul_one]; dsimp only [C0]; omega
    | and A B ihA ihB =>
      have hS := (hCbin lit A (A.subst σ) B (B.subst σ) (3 * (A.size + B.size + 1))
        (by omega) (by omega) ((hsub_sz A).trans (by omega)) (by omega)
        ((hsub_sz B).trans (by omega))).1
      exact hbin .and (fun _ _ => rfl) ihA ihB hS
    | or A B ihA ihB =>
      have hS := (hCbin lit A (A.subst σ) B (B.subst σ) (3 * (A.size + B.size + 1))
        (by omega) (by omega) ((hsub_sz A).trans (by omega)) (by omega)
        ((hsub_sz B).trans (by omega))).2.1
      exact hbin .or (fun _ _ => rfl) ihA ihB hS
    | imp A B ihA ihB =>
      have hS := (hCbin lit A (A.subst σ) B (B.subst σ) (3 * (A.size + B.size + 1))
        (by omega) (by omega) ((hsub_sz A).trans (by omega)) (by omega)
        ((hsub_sz B).trans (by omega))).2.2
      exact hbin imp (fun _ _ => rfl) ihA ihB hS
  obtain ⟨L, hL, hm, hsz⟩ := hmain ψ
  refine ⟨L, hL, hm, hsz.trans ?_⟩
  rw [sq, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C0 (Nat.le_succ _))

/-- Every tautology `ψ` of symbol size `≤ 15` over at most two atoms `v₀, v₁` has a closed `Frege`
proof of fixed constant symbol size `≤ C`. -/
private theorem exists_frege_taut_two_vars :
    ∃ C : ℕ, ∀ {V : Type*} (ψ : Formula V) (v₀ v₁ : V),
      (∀ σ, ψ.eval σ = true) →
      (∀ u ∈ ψ.atoms, u = v₀ ∨ u = v₁) →
      ψ.size ≤ 15 →
      ∃ L, Frege.IsProof [] L ∧ ψ ∈ L ∧ proofSize L ≤ C := by
  obtain ⟨Cev, hCev⟩ := exists_frege_eval_closed
  obtain ⟨Csub, hCsub⟩ := exists_frege_iff_subst_one
  obtain ⟨Ccomb, hCcomb⟩ := frege_schema_size (k := 5)
    (imp (imp (var 0) (Formula.iff (var 2) (var 3)))
      (imp (imp (var 1) (Formula.iff (var 3) (var 4)))
        (imp (var 4) (imp (var 0) (imp (var 1) (var 2))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl)
  obtain ⟨Cem, hCem⟩ := frege_schema_size (k := 2)
    (imp (imp (var 0) (var 1)) (imp (imp (Proposition.neg (var 0)) (var 1)) (var 1)))
    (fun σ => by
      simp only [Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  let Ccase := Csub * 16 ^ 2 + Csub * 46 ^ 2 + Cev * 136 ^ 2 + 135 * Ccomb + 2000
  refine ⟨4 * Ccase + 1000 * Cem + 10000, fun {V} ψ v₀ v₁ htaut hvars hsz => ?_⟩
  classical
  have hcase : ∀ b₀ b₁ : Bool,
      ∃ L, Frege.IsProof [] L ∧
        imp (if b₀ then var v₀ else Proposition.neg (var v₀))
          (imp (if b₁ then var v₁ else Proposition.neg (var v₁)) ψ) ∈ L ∧
        proofSize L ≤ Ccase := by
    intro b₀ b₁
    let l₀ : Formula V := if b₀ then var v₀ else Proposition.neg (var v₀)
    let l₁ : Formula V := if b₁ then var v₁ else Proposition.neg (var v₁)
    let σ₀ : V → Formula V := fun x => if x = v₀ then boolConst b₀ else var x
    let σ₁ : V → Formula V := fun x => if x = v₁ then boolConst b₁ else var x
    let ψ₁ := ψ.subst σ₀
    let ψ₂ := ψ₁.subst σ₁
    have hσ0 : ∀ x, (σ₀ x).size ≤ 3 := fun x => by
      dsimp only [σ₀]; split_ifs
      · exact size_boolConst_le b₀
      · simp [Proposition.size]
    have hσ1 : ∀ x, (σ₁ x).size ≤ 3 := fun x => by
      dsimp only [σ₁]; split_ifs
      · exact size_boolConst_le b₁
      · simp [Proposition.size]
    have hsz1 : ψ₁.size ≤ 45 := by
      have h := size_subst_le hσ0 ψ
      have hm : max 1 3 = 3 := rfl
      rw [hm] at h
      change ψ₁.size ≤ ψ.size * 3 at h
      omega
    have hsz2 : ψ₂.size ≤ 135 := by
      have h := size_subst_le hσ1 ψ₁
      have hm : max 1 3 = 3 := rfl
      rw [hm] at h
      change ψ₂.size ≤ ψ₁.size * 3 at h
      omega
    have hvars2 : ψ₂.atoms = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro u hu
      rw [mem_atoms_subst_iff] at hu
      obtain ⟨w, hw1, huw⟩ := hu
      rw [mem_atoms_subst_iff] at hw1
      obtain ⟨a, ha, hwa⟩ := hw1
      rcases hvars a ha with rfl | rfl
      · simp only [σ₀, ↓reduceIte, atoms_boolConst] at hwa; cases hwa
      · by_cases h10 : a = v₀
        · simp only [σ₀, h10, ↓reduceIte, atoms_boolConst] at hwa; cases hwa
        · simp only [σ₀, h10, ↓reduceIte, Proposition.atoms, List.mem_singleton] at hwa
          subst hwa
          simp only [σ₁, ↓reduceIte, atoms_boolConst] at huw; cases huw
    have hev2 : ψ₂.eval (fun _ => false) = true := by
      rw [eval_subst_bool, eval_subst_bool]
      exact htaut _
    obtain ⟨L1, hL1, hm1, hszL1⟩ := hCsub ψ v₀ b₀
    obtain ⟨L2, hL2, hm2, hszL2⟩ := hCsub ψ₁ v₁ b₁
    obtain ⟨L3, hL3, hm3, hszL3⟩ := hCev [] ψ₂ hvars2
    simp only [hev2, ↓reduceIte] at hm3
    obtain ⟨Lc, hLc, hmc, hszLc⟩ := hCcomb [] ![l₀, l₁, ψ, ψ₁, ψ₂] 135 (fun i => by
      fin_cases i
      · cases b₀ <;> simp [l₀, Proposition.neg, Bot.bot, Proposition.size]
      · cases b₁ <;> simp [l₁, Proposition.neg, Bot.bot, Proposition.size]
      · exact hsz.trans (by omega)
      · exact hsz1.trans (by omega)
      · exact hsz2)
    have hmc' : imp (imp l₀ (Formula.iff ψ ψ₁))
        (imp (imp l₁ (Formula.iff ψ₁ ψ₂)) (imp ψ₂ (imp l₀ (imp l₁ ψ)))) ∈ Lc := hmc
    have hm1' : imp l₀ (Formula.iff ψ ψ₁) ∈ L1 := hm1
    have hm2' : imp l₁ (Formula.iff ψ₁ ψ₂) ∈ L2 := hm2
    obtain ⟨L, hL, hm, hszL⟩ := frege_mp3 hL1 hm1' hL2 hm2' hL3 hm3 hLc hmc'
    refine ⟨L, hL, hm, ?_⟩
    have hl0 : l₀.size ≤ 3 := by cases b₀ <;> simp [l₀, Proposition.neg, Bot.bot, Proposition.size]
    have hl1 : l₁.size ≤ 3 := by cases b₁ <;> simp [l₁, Proposition.neg, Bot.bot, Proposition.size]
    have hb1 : proofSize L1 ≤ Csub * 16 ^ 2 :=
      hszL1.trans (Nat.mul_le_mul_left Csub (Nat.pow_le_pow_left (by omega) 2))
    have hb2 : proofSize L2 ≤ Csub * 46 ^ 2 :=
      hszL2.trans (Nat.mul_le_mul_left Csub (Nat.pow_le_pow_left (by omega) 2))
    have hb3 : proofSize L3 ≤ Cev * 136 ^ 2 :=
      hszL3.trans (Nat.mul_le_mul_left Cev (Nat.pow_le_pow_left (by omega) 2))
    have hbc : proofSize Lc ≤ 135 * Ccomb := by
      have hm : max 1 135 = 135 := rfl
      rw [hm, mul_comm] at hszLc; exact hszLc
    simp only [Proposition.size, Formula.size_iff] at hszL
    dsimp only [Ccase]
    omega
  have hcombine_em : ∀ (v : V) (A : Formula V) (Lt Lf : List (Formula V)),
      A.size ≤ 20 →
      Frege.IsProof [] Lt → imp (var v) A ∈ Lt →
      Frege.IsProof [] Lf → imp (Proposition.neg (var v)) A ∈ Lf →
      ∃ L, Frege.IsProof [] L ∧ A ∈ L ∧
        proofSize L ≤ proofSize Lt + proofSize Lf + 20 * Cem + 100 := by
    intro v A Lt Lf hA hLt hmt hLf hmf
    obtain ⟨Le, hLe, hme, hsze⟩ := hCem [] ![var v, A] 20 (fun i => by
      fin_cases i
      · simp [Proposition.size]
      · exact hA)
    have hme' : imp (imp (var v) A) (imp (imp (Proposition.neg (var v)) A) A) ∈ Le := hme
    obtain ⟨L, hL, hm, hszL⟩ := frege_mp2 hLt hmt hLf hmf hLe hme'
    have hm' : max 1 20 = 20 := rfl
    rw [hm', mul_comm] at hsze
    simp only [Proposition.size] at hszL
    exact ⟨L, hL, hm, by omega⟩
  obtain ⟨Ltt, hLtt, hmtt, hsztt⟩ := hcase true true
  obtain ⟨Ltf, hLtf, hmtf, hsztf⟩ := hcase true false
  obtain ⟨Lft, hLft, hmft, hszft⟩ := hcase false true
  obtain ⟨Lff, hLff, hmff, hszff⟩ := hcase false false
  obtain ⟨Lt1, hLt1, hmt1, hszt1⟩ := hcombine_em v₀ (imp (var v₁) ψ) Ltt Lft
    (by simp [Proposition.size]; omega) hLtt hmtt hLft hmft
  obtain ⟨Lf1, hLf1, hmf1, hszf1⟩ := hcombine_em v₀ (imp (Proposition.neg (var v₁)) ψ) Ltf Lff
    (by simp [Proposition.size]; omega) hLtf hmtf hLff hmff
  obtain ⟨Lfin, hLfin, hmfin, hszfin⟩ := hcombine_em v₁ ψ Lt1 Lf1
    (by omega) hLt1 hmt1 hLf1 hmf1
  refine ⟨Lfin, hLfin, hmfin, ?_⟩
  omega

/-- Constant-size `Frege` equivalence between `gateFormula w line` and its explicit formula for any
De Morgan gate `line` (without unfolding opaque `gateFormula`). -/
private theorem exists_frege_gateFormula_iff :
    ∃ C : ℕ, ∀ {V : Type*} {N g : ℕ} (w : Wire N g → V) (line : Line Boolean.signature N g)
      (expected : Formula V),
      (∀ σ : V → Bool, (gateFormula w line).eval σ = expected.eval σ) →
      (∀ u ∈ expected.atoms, ∃ a, u = w (line.wires a)) →
      expected.size ≤ 3 →
      ∃ L, Frege.IsProof [] L ∧ Formula.iff (gateFormula w line) expected ∈ L ∧
        proofSize L ≤ C := by
  obtain ⟨Ct, hCt⟩ := exists_frege_taut_two_vars
  obtain ⟨Cev, hCev⟩ := exists_frege_eval_closed
  refine ⟨Ct + Cev * 16 ^ 2, fun {V N g} w line expected hev hvars hexp_sz => ?_⟩
  obtain ⟨op, ws⟩ := line
  have htaut : ∀ σ : V → Bool, (Formula.iff (gateFormula w ⟨op, ws⟩) expected).eval σ = true := by
    intro σ
    simp only [Formula.eval_iff, hev σ, decide_true]
  have hsz : (Formula.iff (gateFormula w ⟨op, ws⟩) expected).size ≤ 15 := by
    have hg := size_gateFormula_le w ⟨op, ws⟩
    simp only [Formula.size_iff]; omega
  cases op with
  | const b =>
    have hv_nil : (Formula.iff (gateFormula w ⟨.const b, ws⟩) expected).atoms = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro u hu
      rcases mem_atoms_iff.1 hu with h1 | h2
      · obtain ⟨a, -⟩ := mem_atoms_gateFormula h1; exact a.elim0
      · obtain ⟨a, -⟩ := hvars u h2; exact a.elim0
    obtain ⟨L, hL, hm, hszL⟩ := hCev [] (Formula.iff (gateFormula w ⟨.const b, ws⟩) expected) hv_nil
    rw [htaut (fun _ => false)] at hm
    refine ⟨L, hL, hm, hszL.trans ?_⟩
    have h1 := Nat.mul_le_mul_left Cev (Nat.pow_le_pow_left (by omega :
      (Formula.iff (gateFormula w ⟨.const b, ws⟩) expected).size + 1 ≤ 16) 2)
    omega
  | not =>
    obtain ⟨L, hL, hm, hszL⟩ := hCt _ (w (ws 0)) (w (ws 0)) htaut (fun u hu => by
      rcases mem_atoms_iff.1 hu with h1 | h2
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula h1
        rw [Fin.eq_zero a] at ha; exact Or.inl ha
      · obtain ⟨a, ha⟩ := hvars u h2
        rw [Fin.eq_zero a] at ha; exact Or.inl ha) hsz
    exact ⟨L, hL, hm, hszL.trans (by omega)⟩
  | and =>
    obtain ⟨L, hL, hm, hszL⟩ := hCt _ (w (ws 0)) (w (ws 1)) htaut (fun u hu => by
      rcases mem_atoms_iff.1 hu with h1 | h2
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula h1
        fin_cases a
        · exact Or.inl ha
        · exact Or.inr ha
      · obtain ⟨a, ha⟩ := hvars u h2
        fin_cases a
        · exact Or.inl ha
        · exact Or.inr ha) hsz
    exact ⟨L, hL, hm, hszL.trans (by omega)⟩
  | or =>
    obtain ⟨L, hL, hm, hszL⟩ := hCt _ (w (ws 0)) (w (ws 1)) htaut (fun u hu => by
      rcases mem_atoms_iff.1 hu with h1 | h2
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula h1
        fin_cases a
        · exact Or.inl ha
        · exact Or.inr ha
      · obtain ⟨a, ha⟩ := hvars u h2
        fin_cases a
        · exact Or.inl ha
        · exact Or.inr ha) hsz
    exact ⟨L, hL, hm, hszL.trans (by omega)⟩

private theorem frege_schema_compile_atom :
    ∃ C : ℕ, ∀ {V : Type*} (H a : Formula V) (M : ℕ), H.size ≤ M → a.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧ imp H (Formula.iff a a) ∈ L ∧ proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 2)
    (imp (var 0) (Formula.iff (var 1) (var 1)))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> rfl)
  refine ⟨C, fun H a M hH ha => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a] M (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_schema_iff_trans_under :
    ∃ C : ℕ, ∀ {V : Type*} (H a b c : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → b.size ≤ M → c.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (imp H (Formula.iff a b))
          (imp (Formula.iff b c) (imp H (Formula.iff a c))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 4)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (Formula.iff (var 2) (var 3)) (imp (var 0) (Formula.iff (var 1) (var 3)))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  refine ⟨C, fun H a b c M hH ha hb hc => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a, b, c] M (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_schema_compile_and :
    ∃ C : ℕ, ∀ {V : Type*} (H a A b B r : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → A.size ≤ M → b.size ≤ M → B.size ≤ M → r.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (imp H (Formula.iff a A))
          (imp (imp H (Formula.iff b B))
            (imp (imp H (Formula.iff r (.and a b)))
              (imp H (Formula.iff r (.and A B))))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 6)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (imp (var 0) (Formula.iff (var 5) (.and (var 1) (var 3))))
          (imp (var 0) (Formula.iff (var 5) (.and (var 2) (var 4)))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;> rfl)
  refine ⟨C, fun H a A b B r M hH ha hA hb hB hr => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a, A, b, B, r] M (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_schema_compile_or :
    ∃ C : ℕ, ∀ {V : Type*} (H a A b B r : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → A.size ≤ M → b.size ≤ M → B.size ≤ M → r.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (imp H (Formula.iff a A))
          (imp (imp H (Formula.iff b B))
            (imp (imp H (Formula.iff r (.or a b)))
              (imp H (Formula.iff r (.or A B))))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 6)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (imp (var 0) (Formula.iff (var 5) (.or (var 1) (var 3))))
          (imp (var 0) (Formula.iff (var 5) (.or (var 2) (var 4)))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_or_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;> rfl)
  refine ⟨C, fun H a A b B r M hH ha hA hb hB hr => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a, A, b, B, r] M (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_schema_compile_imp :
    ∃ C : ℕ, ∀ {V : Type*} (H a A b B na r : Formula V) (M : ℕ),
      H.size ≤ M → a.size ≤ M → A.size ≤ M → b.size ≤ M → B.size ≤ M →
      na.size ≤ M → r.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (imp H (Formula.iff a A))
          (imp (imp H (Formula.iff b B))
            (imp (imp H (Formula.iff na (Proposition.neg a)))
              (imp (imp H (Formula.iff r (.or na b)))
                (imp H (Formula.iff r (imp A B)))))) ∈ L ∧
        proofSize L ≤ C * (M + 1) := by
  obtain ⟨C, hC⟩ := frege_schema_size (k := 7)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2)))
      (imp (imp (var 0) (Formula.iff (var 3) (var 4)))
        (imp (imp (var 0) (Formula.iff (var 5) (Proposition.neg (var 1))))
          (imp (imp (var 0) (Formula.iff (var 6) (.or (var 5) (var 3))))
            (imp (var 0) (Formula.iff (var 6) (imp (var 2) (var 4))))))))
    (fun σ => by
      simp only [Formula.iff, Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_or_bool, Proposition.eval_bot_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> cases σ 5 <;>
        cases σ 6 <;> rfl)
  refine ⟨C, fun H a A b B na r M hH ha hA hb hB hna hr => ?_⟩
  obtain ⟨L, hL, hm, hsz⟩ := hC [] ![H, a, A, b, B, na, r] M
    (fun i => by fin_cases i <;> assumption)
  exact ⟨L, hL, hm, hsz.trans (Nat.mul_le_mul_left C (Nat.max_le.2 ⟨by omega, by omega⟩))⟩

private theorem frege_compile_bin_step {V : Type*} (H a A b B r gAB fAB : Formula V)
    (LA LB LG LS : List (Formula V))
    (hLA : Frege.IsProof [] LA) (hmA : imp H (Formula.iff a A) ∈ LA)
    (hLB : Frege.IsProof [] LB) (hmB : imp H (Formula.iff b B) ∈ LB)
    (hLG : Frege.IsProof [] LG) (hmG : imp H (Formula.iff r gAB) ∈ LG)
    (hLS : Frege.IsProof [] LS)
    (hmS : imp (imp H (Formula.iff a A))
      (imp (imp H (Formula.iff b B))
        (imp (imp H (Formula.iff r gAB))
          (imp H (Formula.iff r fAB)))) ∈ LS) :
    ∃ L, Frege.IsProof [] L ∧ imp H (Formula.iff r fAB) ∈ L ∧
      proofSize L ≤ proofSize LA + proofSize LB + proofSize LG + proofSize LS +
        8 * H.size + 8 * b.size + 8 * B.size + 12 * r.size + 8 * gAB.size + 12 * fAB.size + 60 := by
  obtain ⟨L, hL, hm, hsz⟩ := frege_mp3 hLA hmA hLB hmB hLG hmG hLS hmS
  exact ⟨L, hL, hm, by simp only [Proposition.size, Formula.size_iff] at hsz; omega⟩

private theorem frege_compile_imp_step {V : Type*} (H a A b B na r : Formula V)
    (LA LB L1 L2 LS : List (Formula V))
    (hLA : Frege.IsProof [] LA) (hmA : imp H (Formula.iff a A) ∈ LA)
    (hLB : Frege.IsProof [] LB) (hmB : imp H (Formula.iff b B) ∈ LB)
    (hL1 : Frege.IsProof [] L1) (hm1 : imp H (Formula.iff na (Proposition.neg a)) ∈ L1)
    (hL2 : Frege.IsProof [] L2) (hm2 : imp H (Formula.iff r (.or na b)) ∈ L2)
    (hLS : Frege.IsProof [] LS)
    (hmS : imp (imp H (Formula.iff a A))
      (imp (imp H (Formula.iff b B))
        (imp (imp H (Formula.iff na (Proposition.neg a)))
          (imp (imp H (Formula.iff r (.or na b)))
            (imp H (Formula.iff r (imp A B)))))) ∈ LS) :
    ∃ L, Frege.IsProof [] L ∧ imp H (Formula.iff r (imp A B)) ∈ L ∧
      proofSize L ≤ proofSize LA + proofSize LB + proofSize L1 + proofSize L2 + proofSize LS +
        16 * H.size + 16 * a.size + 16 * A.size + 16 * b.size + 16 * B.size +
        16 * na.size + 16 * r.size + 160 := by
  obtain ⟨L, hL, hm, hsz⟩ := frege_mp4 hLA hmA hLB hmB hL1 hm1 hL2 hm2 hLS hmS
  exact ⟨L, hL, hm, by
    simp only [Proposition.size, Formula.size_iff, Proposition.neg, Bot.bot] at hsz; omega⟩

/-- Extract `H → (var (w out) ↔ expected)` from `circuitExtLines w q` whenever `q` extends
`p.gate line`. -/
private theorem exists_frege_ext_gate_expected :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (line : Line Boolean.signature N g)
      (q : Program Boolean.signature N gq) (w : Wire N gq → V)
      (hle : g + 1 ≤ gq) (_hex : ProgramExtends (p.gate line) q hle)
      (expected : Formula V),
      (∀ σ : V → Bool, (gateFormula ((w ∘ wireCastLE hle) ∘ Wire.castSucc) line).eval σ =
        expected.eval σ) →
      (∀ u ∈ expected.atoms,
        ∃ a, u = ((w ∘ wireCastLE hle) ∘ Wire.castSucc) (line.wires a)) →
      expected.size ≤ 3 →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (wireCastLE hle (.gate (Fin.last g))))) expected) ∈ L ∧
        proofSize L ≤ C * (gq + 1) * ((andList (circuitExtLines w q)).size + 1) := by
  obtain ⟨Cel, hCel⟩ := exists_frege_andList_elim
  obtain ⟨Cgf, hCgf⟩ := exists_frege_gateFormula_iff
  obtain ⟨Ctr, hCtr⟩ := frege_schema_iff_trans_under
  refine ⟨Cel + Cgf + 4 * Ctr + 200,
    fun {V N g gq} p line q w hle hex expected hev hvars hexp => ?_⟩
  let H := andList (circuitExtLines w q)
  let rAtom : Formula V := var (w (wireCastLE hle (.gate (Fin.last g))))
  let gF : Formula V := gateFormula ((w ∘ wireCastLE hle) ∘ Wire.castSucc) line
  have hmem : Formula.iff rAtom gF ∈ circuitExtLines w q := by
    refine hex.mem_circuitExtLines w ?_
    rw [circuitExtLines_gate]
    exact List.mem_cons_self
  obtain ⟨Lel, hLel, hmel, hszel⟩ := hCel [] (circuitExtLines w q) hmem
  rw [length_circuitExtLines] at hszel
  obtain ⟨Lgf, hLgf, hmgf, hszgf⟩ := hCgf ((w ∘ wireCastLE hle) ∘ Wire.castSucc) line
    expected hev hvars hexp
  have hgF_sz : gF.size ≤ 3 := size_gateFormula_le _ _
  obtain ⟨Ltr, hLtr, hmtr, hsztr⟩ := hCtr H rAtom gF expected (H.size + 3)
    (by omega) (by simp [rAtom, Proposition.size]) (by omega) (by omega)
  obtain ⟨L, hL, hm, hsz⟩ := frege_mp2 hLel hmel hLgf hmgf hLtr hmtr
  refine ⟨L, hL, hm, ?_⟩
  have hK : H.size + 1 ≤ (gq + 1) * (H.size + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
  let K := (gq + 1) * (H.size + 1)
  have hszel' : proofSize Lel ≤ Cel * K := by simpa only [K, mul_assoc] using hszel
  have h1 : proofSize Ltr ≤ 4 * Ctr * K :=
    scale_mul_le hsztr
      ((by omega : H.size + 3 + 1 ≤ 4 * (H.size + 1)).trans (Nat.mul_le_mul_left 4 hK))
  have h2 : proofSize Lgf ≤ Cgf * K :=
    hszgf.trans (Nat.le_mul_of_pos_right Cgf (Nat.mul_pos (Nat.succ_pos gq) (Nat.succ_pos _)))
  have hrA : rAtom.size = 1 := rfl
  have h3 : (Formula.iff gF expected).size + 2 * (imp H (Formula.iff rAtom expected)).size + 1 ≤
      200 * K := by
    have hlin : (Formula.iff gF expected).size + 2 * (imp H (Formula.iff rAtom expected)).size + 1 ≤
        200 * (H.size + 1) := by
      simp only [Proposition.size, Formula.size_iff, hrA]; omega
    exact hlin.trans (Nat.mul_le_mul_left 200 hK)
  have hsum : Cel * K + Cgf * K + 4 * Ctr * K + 200 * K =
      (Cel + Cgf + 4 * Ctr + 200) * (gq + 1) * (H.size + 1) := by dsimp only [K]; ring
  change proofSize L ≤ (Cel + Cgf + 4 * Ctr + 200) * (gq + 1) * (H.size + 1)
  rw [← hsum]
  simp only [Proposition.size, Formula.size_iff] at hsz h3
  dsimp only [H, rAtom, gF] at hsz hszel' h1 h2 h3
  clear * - hsz hszel' h1 h2 h3
  omega

private theorem wireCastLE_castSucc {N g₁ g₂ : ℕ} (h : g₁ + 1 ≤ g₂) (u : Wire N g₁) :
    wireCastLE h u.castSucc = wireCastLE (Nat.le_of_succ_le h) u := by
  cases u <;> rfl

private theorem size_subst_var_eq {α β : Type*} (f : α → β) (ψ : Formula α) :
    (ψ.subst (var ∘ f)).size = ψ.size := by
  simpa [proofSize_cons, proofSize_nil] using proofSize_map_var (f := f) [ψ]

private theorem compileStep_sum_bound {C0 c a b K : ℕ} (hC : c ≤ C0) :
    C0 * a * K + C0 * b * K + c * K ≤ C0 * (a + b + 1) * K := by
  have h1 : C0 * a * K + C0 * b * K + C0 * K = C0 * (a + b + 1) * K := by ring
  have h2 : c * K ≤ C0 * K := Nat.mul_le_mul_right K hC
  omega

/-- **Polynomial-size `Frege` equivalence between a compiled circuit's output and the formula**:
from `andList (circuitExtLines w q)`, `Frege` proves
`var (w out) ↔ ψ.subst (var ∘ fun i => w (.input i))` in symbol size linear in `ψ.size` times
`(q.size + 1) * (H.size + M + 1)`. -/
private theorem exists_frege_circuitExt_iff_compileFormulaStep :
    ∃ C : ℕ, ∀ {V : Type*} {N g gq : ℕ}
      (p : Program Boolean.signature N g) (ψ : Formula (Fin N))
      (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p ψ).size ≤ gq)
      (_hex : ProgramExtends (compileFormulaStep p ψ).program q hle),
      ψ.size ≤ M →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff (var (w (wireCastLE hle (compileFormulaStep p ψ).out)))
            (ψ.subst (var ∘ fun i => w (.input i)))) ∈ L ∧
        proofSize L ≤
          C * ψ.size * (gq + 1) * ((andList (circuitExtLines w q)).size + M + 1) := by
  obtain ⟨Cext, hCext⟩ := exists_frege_ext_gate_expected
  obtain ⟨Cat, hCat⟩ := frege_schema_compile_atom
  obtain ⟨Cand, hCand⟩ := frege_schema_compile_and
  obtain ⟨Cor, hCor⟩ := frege_schema_compile_or
  obtain ⟨Cimp, hCimp⟩ := frege_schema_compile_imp
  let C0 := 2 * Cext + Cat + Cand + Cor + Cimp + 300
  refine ⟨C0, fun {V N} => ?_⟩
  have hExtK : ∀ {gq Hsz M s : ℕ}, s ≤ Cext * (gq + 1) * (Hsz + 1) →
      s ≤ Cext * ((gq + 1) * (Hsz + M + 1)) := fun h =>
    h.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left Cext (Nat.mul_le_mul_left _ (by omega)))
  have hbin_case : ∀ (isOr : Bool) {g gq : ℕ} (p : Program Boolean.signature N g)
      (A B : Formula (Fin N)) (q : Program Boolean.signature N gq) (w : Wire N gq → V) (M : ℕ)
      (hle : (compileFormulaStep p
        (if isOr then Proposition.or A B else Proposition.and A B)).size ≤ gq)
      (_hex : ProgramExtends (compileFormulaStep p
        (if isOr then Proposition.or A B else Proposition.and A B)).program q hle),
      (if isOr then Proposition.or A B else Proposition.and A B).size ≤ M →
      (∀ {g'} (p' : Program Boolean.signature N g') (hle' : (compileFormulaStep p' A).size ≤ gq),
        ProgramExtends (compileFormulaStep p' A).program q hle' → A.size ≤ M →
        ∃ L, Frege.IsProof [] L ∧
          imp (andList (circuitExtLines w q))
            (Formula.iff (var (w (wireCastLE hle' (compileFormulaStep p' A).out)))
              (A.subst (var ∘ fun i => w (.input i)))) ∈ L ∧
          proofSize L ≤
            C0 * A.size * (gq + 1) * ((andList (circuitExtLines w q)).size + M + 1)) →
      (∀ {g'} (p' : Program Boolean.signature N g') (hle' : (compileFormulaStep p' B).size ≤ gq),
        ProgramExtends (compileFormulaStep p' B).program q hle' → B.size ≤ M →
        ∃ L, Frege.IsProof [] L ∧
          imp (andList (circuitExtLines w q))
            (Formula.iff (var (w (wireCastLE hle' (compileFormulaStep p' B).out)))
              (B.subst (var ∘ fun i => w (.input i)))) ∈ L ∧
          proofSize L ≤
            C0 * B.size * (gq + 1) * ((andList (circuitExtLines w q)).size + M + 1)) →
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w q))
          (Formula.iff
            (var (w (wireCastLE hle (compileFormulaStep p
              (if isOr then Proposition.or A B else Proposition.and A B)).out)))
            ((if isOr then Proposition.or A B else Proposition.and A B).subst
              (var ∘ fun i => w (.input i)))) ∈ L ∧
        proofSize L ≤
          C0 * (if isOr then Proposition.or A B else Proposition.and A B).size * (gq + 1) *
            ((andList (circuitExtLines w q)).size + M + 1) := by
    intro isOr g gq p A B q w M hle hex hM ihA ihB
    let H := andList (circuitExtLines w q)
    let K := (gq + 1) * (H.size + M + 1)
    let Mbig := H.size + M
    have hK_ge : Mbig + 1 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
    have hA_sub_sz := size_subst_var_eq (fun i => w (.input i)) A
    have hB_sub_sz := size_subst_var_eq (fun i => w (.input i)) B
    have hsz_AB_eq : (if isOr then Proposition.or A B else Proposition.and A B).size =
        A.size + B.size + 1 := by cases isOr <;> rfl
    have hA_M : A.size ≤ M := by omega
    have hB_M : B.size ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    obtain ⟨hexA, -, -⟩ := compileFormulaStep_spec A p
    obtain ⟨hexB, -, -⟩ := compileFormulaStep_spec B (compileFormulaStep p A).program
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    have hsz_step : (compileFormulaStep p
        (if isOr then Proposition.or A B else Proposition.and A B)).size = rB.size + 1 := by
      cases isOr <;> rfl
    have hle' : rB.size + 1 ≤ gq := hsz_step ▸ hle
    have hexB_q : ProgramExtends rB.program q (Nat.le_of_succ_le hle') := by
      cases isOr <;> exact ProgramExtends.trans (.step (.refl rB.program) _) hex
    have hexA_q : ProgramExtends rA.program q (rB.le_size.trans (Nat.le_of_succ_le hle')) :=
      hexB.trans hexB_q
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA p _ hexA_q hA_M
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB rA.program _ hexB_q hB_M
    let aAtom : Formula V := var (w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le hle')) rA.out))
    let bAtom : Formula V := var (w (wireCastLE (Nat.le_of_succ_le hle') rB.out))
    let rAtom : Formula V := var (w (wireCastLE hle' (.gate (Fin.last rB.size))))
    let gAB : Formula V := if isOr then Proposition.or aAtom bAtom else Proposition.and aAtom bAtom
    let fAB : Formula V := if isOr
      then Proposition.or (A.subst (var ∘ fun i => w (.input i)))
        (B.subst (var ∘ fun i => w (.input i)))
      else Proposition.and (A.subst (var ∘ fun i => w (.input i)))
        (B.subst (var ∘ fun i => w (.input i)))
    have hw0 : ((w ∘ wireCastLE hle') ∘ Wire.castSucc) (wireCastLE rB.le_size rA.out) =
        w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le hle')) rA.out) := by
      change w (wireCastLE hle' (wireCastLE rB.le_size rA.out).castSucc) = _
      rw [wireCastLE_castSucc, wireCastLE_trans]
    have hw1 : ((w ∘ wireCastLE hle') ∘ Wire.castSucc) rB.out =
        w (wireCastLE (Nat.le_of_succ_le hle') rB.out) :=
      congrArg w (wireCastLE_castSucc hle' rB.out)
    have hvars_gAB : ∀ u ∈ gAB.atoms,
        u = ((w ∘ wireCastLE hle') ∘ Wire.castSucc) (wireCastLE rB.le_size rA.out) ∨
        u = ((w ∘ wireCastLE hle') ∘ Wire.castSucc) rB.out := fun u hu => by
      have hu' : u = w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le hle')) rA.out) ∨
          u = w (wireCastLE (Nat.le_of_succ_le hle') rB.out) := by
        cases isOr <;>
          simpa [gAB, aAtom, bAtom, Proposition.atoms] using hu
      exact hu'.imp (·.trans hw0.symm) (·.trans hw1.symm)
    have hsz_gAB : gAB.size = 3 := by cases isOr <;> rfl
    have hGLS : ∃ LG LS, Frege.IsProof [] LG ∧ imp H (Formula.iff rAtom gAB) ∈ LG ∧
        proofSize LG ≤ Cext * K ∧ Frege.IsProof [] LS ∧
        imp (imp H (Formula.iff aAtom (A.subst (var ∘ fun i => w (.input i)))))
          (imp (imp H (Formula.iff bAtom (B.subst (var ∘ fun i => w (.input i)))))
            (imp (imp H (Formula.iff rAtom gAB)) (imp H (Formula.iff rAtom fAB)))) ∈ LS ∧
        proofSize LS ≤ (Cand + Cor) * K := by
      have ha1 : aAtom.size ≤ Mbig := by simp only [aAtom, Proposition.size, Mbig]; omega
      have hb1 : bAtom.size ≤ Mbig := by simp only [bAtom, Proposition.size, Mbig]; omega
      have hr1 : rAtom.size ≤ Mbig := by simp only [rAtom, Proposition.size, Mbig]; omega
      have hA1 : (A.subst (var ∘ fun i => w (.input i))).size ≤ Mbig := by dsimp only [Mbig]; omega
      have hB1 : (B.subst (var ∘ fun i => w (.input i))).size ≤ Mbig := by dsimp only [Mbig]; omega
      have hLG_ex : ∃ LG, Frege.IsProof [] LG ∧ imp H (Formula.iff rAtom gAB) ∈ LG ∧
          proofSize LG ≤ Cext * K := by
        have hmk : ∀ (line : Line Boolean.signature N rB.size)
            (hpx : ProgramExtends (rB.program.gate line) q hle'),
            (∀ σ, (gateFormula ((w ∘ wireCastLE hle') ∘ Wire.castSucc) line).eval σ =
              gAB.eval σ) →
            (∀ u ∈ gAB.atoms, ∃ a,
              u = ((w ∘ wireCastLE hle') ∘ Wire.castSucc) (line.wires a)) →
            ∃ LG, Frege.IsProof [] LG ∧ imp H (Formula.iff rAtom gAB) ∈ LG ∧
              proofSize LG ≤ Cext * K := fun line hpx hev hv => by
          obtain ⟨LG, hLG, hmG, hszG⟩ := hCext rB.program line q w hle' hpx gAB hev hv (by omega)
          exact ⟨LG, hLG, hmG, hExtK hszG⟩
        cases isOr
        · exact hmk ⟨.and, ![wireCastLE rB.le_size rA.out, rB.out]⟩ hex
            (fun σ => by
              rw [eval_gateFormula]; simp only [Boolean.interpretation, Matrix.cons_val_zero,
                Matrix.cons_val_one, gAB, aAtom, bAtom, Bool.false_eq_true, ↓reduceIte,
                Proposition.eval_and_bool, Proposition.eval_atom_bool]
              exact congrArg₂ (· && ·) (congrArg σ hw0) (congrArg σ hw1))
            (fun u hu => (hvars_gAB u hu).elim (⟨0, ·⟩) (⟨1, ·⟩))
        · exact hmk ⟨.or, ![wireCastLE rB.le_size rA.out, rB.out]⟩ hex
            (fun σ => by
              rw [eval_gateFormula]; simp only [Boolean.interpretation, Matrix.cons_val_zero,
                Matrix.cons_val_one, gAB, aAtom, bAtom, ↓reduceIte,
                Proposition.eval_or_bool, Proposition.eval_atom_bool]
              exact congrArg₂ (· || ·) (congrArg σ hw0) (congrArg σ hw1))
            (fun u hu => (hvars_gAB u hu).elim (⟨0, ·⟩) (⟨1, ·⟩))
      have hLS_ex : ∃ LS, Frege.IsProof [] LS ∧
          imp (imp H (Formula.iff aAtom (A.subst (var ∘ fun i => w (.input i)))))
            (imp (imp H (Formula.iff bAtom (B.subst (var ∘ fun i => w (.input i)))))
              (imp (imp H (Formula.iff rAtom gAB)) (imp H (Formula.iff rAtom fAB)))) ∈ LS ∧
          proofSize LS ≤ (Cand + Cor) * K := by
        cases isOr
        · obtain ⟨LS, hLS, hmS, hszS⟩ := hCand H aAtom _ bAtom _ rAtom Mbig
            (by omega) ha1 hA1 hb1 hB1 hr1
          exact ⟨LS, hLS, hmS, hszS.trans (Nat.mul_le_mul (by omega) hK_ge)⟩
        · obtain ⟨LS, hLS, hmS, hszS⟩ := hCor H aAtom _ bAtom _ rAtom Mbig
            (by omega) ha1 hA1 hb1 hB1 hr1
          exact ⟨LS, hLS, hmS, hszS.trans (Nat.mul_le_mul (by omega) hK_ge)⟩
      obtain ⟨LG, hLG, hmG, hG_le⟩ := hLG_ex
      obtain ⟨LS, hLS, hmS, hS_le⟩ := hLS_ex
      exact ⟨LG, LS, hLG, hmG, hG_le, hLS, hmS, hS_le⟩
    obtain ⟨LG, LS, hLG, hmG, hG_le, hLS, hmS, hS_le⟩ := hGLS
    obtain ⟨L, hL, hm, hszL⟩ := frege_compile_bin_step H aAtom _ bAtom _ rAtom gAB fAB
      LA LB LG LS hLA hmA hLB hmB hLG hmG hLS hmS
    have hm_out : imp (andList (circuitExtLines w q))
        (Formula.iff
          (var (w (wireCastLE hle (compileFormulaStep p
            (if isOr then Proposition.or A B else Proposition.and A B)).out)))
          ((if isOr then Proposition.or A B else Proposition.and A B).subst
            (var ∘ fun i => w (.input i)))) ∈ L := by cases isOr <;> exact hm
    refine ⟨L, hL, hm_out, ?_⟩
    have hA_le' : proofSize LA ≤ C0 * A.size * K := by simpa only [K, mul_assoc] using hszA
    have hB_le' : proofSize LB ≤ C0 * B.size * K := by simpa only [K, mul_assoc] using hszB
    have hsz_fAB : fAB.size = A.size + B.size + 1 := by
      cases isOr <;> simp [fAB, Proposition.size, hA_sub_sz, hB_sub_sz]
    have hrem : 8 * H.size + 8 * bAtom.size + 8 * (B.subst (var ∘ fun i => w (.input i))).size +
        12 * rAtom.size + 8 * gAB.size + 12 * fAB.size + 60 ≤ 200 * K :=
      (by simp only [bAtom, rAtom, Proposition.size, hB_sub_sz, hsz_gAB, hsz_fAB, Mbig]; omega :
        _ ≤ 200 * (Mbig + 1)).trans (Nat.mul_le_mul_left 200 hK_ge)
    have hsum := compileStep_sum_bound (C0 := C0) (c := Cext + (Cand + Cor) + 200) (a := A.size)
      (b := B.size) (K := K) (by dsimp only [C0]; omega)
    have hring : Cext * K + (Cand + Cor) * K + 200 * K = (Cext + (Cand + Cor) + 200) * K := by ring
    have hgoal : C0 * (A.size + B.size + 1) * K =
        C0 * (if isOr then Proposition.or A B else Proposition.and A B).size * (gq + 1) *
          (H.size + M + 1) := by rw [hsz_AB_eq]; dsimp only [K]; ring
    rw [← hgoal]; clear * - hszL hA_le' hB_le' hG_le hS_le hrem hsum hring; omega
  intro g gq p ψ
  induction ψ generalizing g with
  | atom i =>
    intro q w M hle _ hM
    let H := andList (circuitExtLines w q)
    have hM1 : 1 ≤ M := by simp only [Proposition.size] at hM; exact hM
    obtain ⟨L, hL, hm, hsz⟩ := hCat H (var (w (.input i))) (H.size + M) (by omega)
      (by simp only [Proposition.size]; omega)
    have hK : H.size + M + 1 ≤ (gq + 1) * (H.size + M + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
    refine ⟨L, hL, hm, ?_⟩
    simp only [Proposition.size, mul_one]
    have h1 : Cat * (H.size + M + 1) ≤ C0 * ((gq + 1) * (H.size + M + 1)) :=
      Nat.mul_le_mul (by dsimp only [C0]; omega) hK
    rw [← mul_assoc] at h1
    exact hsz.trans h1
  | falsum =>
    intro q w M hle hex _
    let H := andList (circuitExtLines w q)
    obtain ⟨L, hL, hm, hsz⟩ := hCext p ⟨.const false, Fin.elim0⟩ q w hle hex ⊥
      (fun σ => by simp [eval_gateFormula, Boolean.interpretation])
      (fun u hu => by simp [Proposition.atoms] at hu) (by simp [Proposition.size])
    refine ⟨L, hL, hm, ?_⟩
    simp only [Proposition.size, mul_one]
    exact hsz.trans (Nat.mul_le_mul (Nat.mul_le_mul_right (gq + 1) (by dsimp only [C0]; omega))
      (by omega))
  | and A B ihA ihB =>
    intro q w M hle hex hM
    exact hbin_case false p A B q w M hle hex hM (fun p' hle' hex' => ihA p' q w M hle' hex')
      (fun p' hle' hex' => ihB p' q w M hle' hex')
  | or A B ihA ihB =>
    intro q w M hle hex hM
    exact hbin_case true p A B q w M hle hex hM (fun p' hle' hex' => ihA p' q w M hle' hex')
      (fun p' hle' hex' => ihB p' q w M hle' hex')
  | imp A B ihA ihB =>
    intro q w M hle hex hM
    let H := andList (circuitExtLines w q)
    let K := (gq + 1) * (H.size + M + 1)
    have hA_M : A.size ≤ M := by simp only [Proposition.size] at hM; omega
    have hB_M : B.size ≤ M := by simp only [Proposition.size] at hM; omega
    obtain ⟨hexA, -, -⟩ := compileFormulaStep_spec A p
    obtain ⟨hexB, -, -⟩ := compileFormulaStep_spec B (compileFormulaStep p A).program
    let rA := compileFormulaStep p A
    let rB := compileFormulaStep rA.program B
    let outA_rB : Wire N rB.size := wireCastLE rB.le_size rA.out
    let p1 := rB.program.gate ⟨.not, ![outA_rB]⟩
    have hex1_q : ProgramExtends p1 q (Nat.le_of_succ_le hle) :=
      ProgramExtends.trans (.step (.refl p1) _) hex
    have hexB_q : ProgramExtends rB.program q (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) :=
      ProgramExtends.trans (.step (.refl rB.program) _) hex1_q
    have hexA_q : ProgramExtends rA.program q
        (rB.le_size.trans (Nat.le_of_succ_le (Nat.le_of_succ_le hle))) :=
      hexB.trans hexB_q
    obtain ⟨LA, hLA, hmA, hszA⟩ := ihA p q w M _ hexA_q hA_M
    obtain ⟨LB, hLB, hmB, hszB⟩ := ihB rA.program q w M _ hexB_q hB_M
    have hA_sub_sz := size_subst_var_eq (fun i => w (.input i)) A
    have hB_sub_sz := size_subst_var_eq (fun i => w (.input i)) B
    let aAtom : Formula V :=
      var (w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le (Nat.le_of_succ_le hle))) rA.out))
    let bAtom : Formula V :=
      var (w (wireCastLE (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) rB.out))
    let naAtom : Formula V :=
      var (w (wireCastLE (Nat.le_of_succ_le hle) (.gate (Fin.last rB.size))))
    let rAtom : Formula V := var (w (wireCastLE hle (.gate (Fin.last (rB.size + 1)))))
    have hna0 : ((w ∘ wireCastLE (Nat.le_of_succ_le hle)) ∘ Wire.castSucc) outA_rB =
        w (wireCastLE (rB.le_size.trans (Nat.le_of_succ_le (Nat.le_of_succ_le hle))) rA.out) := by
      change w (wireCastLE (Nat.le_of_succ_le hle) (wireCastLE rB.le_size rA.out).castSucc) = _
      rw [wireCastLE_castSucc, wireCastLE_trans]
    have hor0 : ((w ∘ wireCastLE hle) ∘ Wire.castSucc)
        (.gate (Fin.last rB.size) : Wire N (rB.size + 1)) =
        w (wireCastLE (Nat.le_of_succ_le hle) (.gate (Fin.last rB.size))) := by
      change w (wireCastLE (g₁ := rB.size + 1 + 1) hle
        (Wire.gate (Fin.last rB.size) : Wire N (rB.size + 1)).castSucc) = _
      exact congrArg w (wireCastLE_castSucc (g₁ := rB.size + 1) hle _)
    have hor1 : ((w ∘ wireCastLE hle) ∘ Wire.castSucc) rB.out.castSucc =
        w (wireCastLE (Nat.le_of_succ_le (Nat.le_of_succ_le hle)) rB.out) := by
      change w (wireCastLE (g₁ := rB.size + 1 + 1) hle rB.out.castSucc.castSucc) = _
      rw [wireCastLE_castSucc (g₁ := rB.size + 1) hle, wireCastLE_castSucc (g₁ := rB.size)]
    obtain ⟨L1, hL1, hm1, hsz1⟩ := hCext rB.program ⟨.not, ![outA_rB]⟩ q w
      (Nat.le_of_succ_le hle) hex1_q (Proposition.neg aAtom)
      (fun σ => by
        rw [eval_gateFormula]
        simp only [Boolean.interpretation, Matrix.cons_val_zero, hna0, aAtom, Proposition.neg,
          Proposition.eval_imp_bool, Proposition.eval_bot_bool, Proposition.eval_atom_bool,
          Bool.or_false])
      (fun u hu => by
        simp only [aAtom, Proposition.atoms, List.append_nil,
          List.mem_singleton] at hu
        exact ⟨0, hu.trans hna0.symm⟩)
      (by simp [aAtom, Proposition.size])
    obtain ⟨L2, hL2, hm2, hsz2⟩ := hCext p1
      ⟨.or, ![.gate (Fin.last rB.size), rB.out.castSucc]⟩ q w hle hex (.or naAtom bAtom)
      (fun σ => by
        rw [eval_gateFormula]
        simp only [Boolean.interpretation, Matrix.cons_val_zero, Matrix.cons_val_one,
          naAtom, bAtom, Proposition.eval_or_bool, Proposition.eval_atom_bool]
        exact congrArg₂ (· || ·) (congrArg σ hor0) (congrArg σ hor1))
      (fun u hu => by
        simp only [naAtom, bAtom, Proposition.atoms, List.mem_append,
          List.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨0, hor0.symm⟩
        · exact ⟨1, hor1.symm⟩)
      (by simp [naAtom, bAtom, Proposition.size])
    let Mbig := H.size + M
    have hM1 : 1 ≤ M := by simp only [Proposition.size] at hM; omega
    obtain ⟨LS, hLS, hmS, hszS⟩ := hCimp H aAtom (A.subst (var ∘ fun i => w (.input i)))
      bAtom (B.subst (var ∘ fun i => w (.input i))) naAtom rAtom Mbig
      (by omega) (by simp only [aAtom, Proposition.size, Mbig]; omega) (by omega)
      (by simp only [bAtom, Proposition.size, Mbig]; omega) (by omega)
      (by simp only [naAtom, Proposition.size, Mbig]; omega)
      (by simp only [rAtom, Proposition.size, Mbig]; omega)
    obtain ⟨L, hL, hm, hszL⟩ := frege_compile_imp_step H aAtom _ bAtom _ naAtom rAtom
      LA LB L1 L2 LS hLA hmA hLB hmB hL1 hm1 hL2 hm2 hLS hmS
    refine ⟨L, hL, hm, ?_⟩
    have hK_ge : Mbig + 1 ≤ K := Nat.le_mul_of_pos_left _ (Nat.succ_pos gq)
    have h1_le : proofSize L1 ≤ Cext * K := hExtK hsz1
    have h2_le : proofSize L2 ≤ Cext * K := hExtK hsz2
    have hS_le : proofSize LS ≤ Cimp * K := hszS.trans (Nat.mul_le_mul_left Cimp hK_ge)
    have hA_le' : proofSize LA ≤ C0 * A.size * K := by simpa only [K, mul_assoc] using hszA
    have hB_le' : proofSize LB ≤ C0 * B.size * K := by simpa only [K, mul_assoc] using hszB
    have hrem : 16 * H.size + 16 * aAtom.size + 16 * (A.subst (var ∘ fun i => w (.input i))).size +
        16 * bAtom.size + 16 * (B.subst (var ∘ fun i => w (.input i))).size +
        16 * naAtom.size + 16 * rAtom.size + 160 ≤ 300 * K :=
      (by simp only [aAtom, bAtom, naAtom, rAtom, Proposition.size, hA_sub_sz, hB_sub_sz, Mbig];
          omega : _ ≤ 300 * (Mbig + 1)).trans (Nat.mul_le_mul_left 300 hK_ge)
    have hsum := compileStep_sum_bound (C0 := C0) (c := 2 * Cext + Cimp + 300) (a := A.size)
      (b := B.size) (K := K) (by dsimp only [C0]; omega)
    have hring : Cext * K + Cext * K + Cimp * K + 300 * K = (2 * Cext + Cimp + 300) * K := by ring
    have hgoal : C0 * (A.size + B.size + 1) * K =
        C0 * (imp A B).size * (gq + 1) * (H.size + M + 1) := by
      dsimp only [K]; simp only [Proposition.size]; ring
    rw [← hgoal]
    clear * - hszL hA_le' hB_le' h1_le h2_le hS_le hrem hsum hring
    omega

/-- Specialization at the root of `compileFormula`: from
`andList (circuitExtLines w (compileFormula ψ).program)`, `Frege` derives
`var (w ((compileFormula ψ).outputs 0)) → ψ.subst (var ∘ fun i => w (.input i))` in symbol size
`≤ C * (ψ.size + 1) ^ 3`. -/
private theorem exists_frege_circuitExt_imp_compileFormula :
    ∃ C : ℕ, ∀ {V : Type*} {N : ℕ} (ψ : Formula (Fin N))
      (w : Wire N (compileFormula ψ).size → V),
      ∃ L, Frege.IsProof [] L ∧
        imp (andList (circuitExtLines w (compileFormula ψ).program))
          (imp (var (w ((compileFormula ψ).outputs 0)))
            (ψ.subst (var ∘ fun i => w (.input i)))) ∈ L ∧
        proofSize L ≤ C * (ψ.size + 1) ^ 3 := by
  obtain ⟨Cstep, hCstep⟩ := exists_frege_circuitExt_iff_compileFormulaStep
  obtain ⟨Cproj, hCproj⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (Formula.iff (var 1) (var 2))) (imp (var 0) (imp (var 1) (var 2))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  refine ⟨100 * Cstep + 50 * Cproj + 500, fun {V N} ψ w => ?_⟩
  let r := compileFormulaStep (.empty : Program Boolean.signature N 0) ψ
  let H := andList (circuitExtLines w r.program)
  let outA : Formula V := var (w r.out)
  let ψ' : Formula V := ψ.subst (var ∘ fun i => w (.input i))
  obtain ⟨L1, hL1, hm1, hsz1⟩ := hCstep (.empty : Program Boolean.signature N 0) ψ r.program w
    ψ.size le_rfl (.refl _) le_rfl
  rw [wireCastLE_refl] at hm1
  have hr_sz : r.size ≤ 2 * ψ.size := size_compileFormula_le ψ
  have hH_sz : H.size ≤ 24 * ψ.size + 3 := by
    have h1 := size_andList_le (circuitExtLines w r.program)
    have h2 : proofSize (circuitExtLines w r.program) ≤ 11 * r.size :=
      proofSize_circuitExtLines_le (g := r.size) w r.program
    have h3 : (circuitExtLines w r.program).length = r.size :=
      length_circuitExtLines (g := r.size) w r.program
    have h1' : H.size ≤ proofSize (circuitExtLines w r.program) + r.size + 3 :=
      h3 ▸ h1
    clear * - h1' h2 hr_sz
    omega
  have hψ'_sz : ψ'.size = ψ.size := by
    have := proofSize_map_var (f := fun i => w (.input i)) [ψ]
    simpa [ψ', proofSize_cons, proofSize_nil] using this
  let M := 25 * (ψ.size + 1)
  obtain ⟨Lp, hLp, hmp, hszp⟩ := hCproj [] ![H, outA, ψ'] M (fun i => by
    fin_cases i
    · change H.size ≤ M; dsimp only [M]; omega
    · change outA.size ≤ M; have : outA.size = 1 := rfl; dsimp only [M]; omega
    · change ψ'.size ≤ M; dsimp only [M]; omega)
  have hmp' : imp (imp H (Formula.iff outA ψ')) (imp H (imp outA ψ')) ∈ Lp := hmp
  have hfin := (hL1.append hLp).mp (List.mem_append_right _ hm1) (List.mem_append_left _ hmp')
  refine ⟨_, hfin, List.mem_cons_self, ?_⟩
  have hP1 : (r.size + 1) * (H.size + ψ.size + 1) ≤ 100 * (ψ.size + 1) ^ 2 := by
    have : (r.size + 1) * (H.size + ψ.size + 1) ≤ (2 * (ψ.size + 1)) * (26 * (ψ.size + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc (r.size + 1) * (H.size + ψ.size + 1) ≤ 2 * (ψ.size + 1) * (26 * (ψ.size + 1)) := this
      _ = 52 * (ψ.size + 1) ^ 2 := by ring
      _ ≤ 100 * (ψ.size + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hL1_le : proofSize L1 ≤ 100 * Cstep * (ψ.size + 1) ^ 3 := by
    have h1 : Cstep * ψ.size * (r.size + 1) * (H.size + ψ.size + 1) ≤
        Cstep * (ψ.size + 1) * (100 * (ψ.size + 1) ^ 2) := by
      rw [mul_assoc (Cstep * ψ.size)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left Cstep (Nat.le_succ _)) hP1
    have h2 : Cstep * (ψ.size + 1) * (100 * (ψ.size + 1) ^ 2) =
        100 * Cstep * (ψ.size + 1) ^ 3 := by ring
    exact hsz1.trans (h1.trans h2.le)
  have hLp_le : proofSize Lp ≤ 50 * Cproj * (ψ.size + 1) ^ 3 := by
    have h1 : max 1 M ≤ 50 * (ψ.size + 1) ^ 3 := by
      have hcube : ψ.size + 1 ≤ (ψ.size + 1) ^ 3 :=
        Nat.le_self_pow (by decide) (ψ.size + 1)
      exact Nat.max_le.2 ⟨by omega, by dsimp only [M]; omega⟩
    exact hszp.trans ((Nat.mul_le_mul_left Cproj h1).trans (by ring_nf; exact le_rfl))
  have hhead : (imp H (imp outA ψ')).size ≤ 500 * (ψ.size + 1) ^ 3 := by
    have hcube : ψ.size + 1 ≤ (ψ.size + 1) ^ 3 := Nat.le_self_pow (by decide) (ψ.size + 1)
    simp only [Proposition.size, outA, hψ'_sz]; omega
  simp only [proofSize_cons, proofSize_append]
  have htot : 100 * Cstep * (ψ.size + 1) ^ 3 + 50 * Cproj * (ψ.size + 1) ^ 3 +
      500 * (ψ.size + 1) ^ 3 = (100 * Cstep + 50 * Cproj + 500) * (ψ.size + 1) ^ 3 := by ring
  omega

/-! #### Explicit Resolution Verifier Circuit Family, `HasPolyReflection`, and Simulation -/

/-- Input-wire index map embedding `ResRFNVar n m s` (for `s = L / (2 * n) > 0`) into the
`2 * m * n + L` input wires of `resVerifierCircuit n m L`. -/
@[expose] def resInputIdx (n m L : ℕ) (hn : 0 < n) (hL : 2 * n ≤ L) :
    ResRFNVar n m (L / (2 * n)) → Fin (2 * m * n + L)
  | .posInit j i => Fin.castAdd L ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩
  | .negInit j i => Fin.castAdd L ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩
  | .posLine t i => Fin.natAdd (2 * m * n) ⟨2 * (t.val * n + i.val), by
      have hdiv : 2 * (L / (2 * n)) * n ≤ L := by
        have := Nat.div_mul_le_self L (2 * n)
        have heq : 2 * (L / (2 * n)) * n = L / (2 * n) * (2 * n) := by ring
        omega
      have ht := matPosIdx_lt t i
      omega⟩
  | .negLine t i => Fin.natAdd (2 * m * n) ⟨2 * (t.val * n + i.val) + 1, by
      have hdiv : 2 * (L / (2 * n)) * n ≤ L := by
        have := Nat.div_mul_le_self L (2 * n)
        have heq : 2 * (L / (2 * n)) * n = L / (2 * n) * (2 * n) := by ring
        omega
      have ht := matNegIdx_lt t i
      omega⟩
  | .val _ | .extValid | .extSat | .extLine _ => ⟨0, by omega⟩

/-- Injective variable embedding `ResRFNVar n m (L / (2 * n)) → RFNVar n m L` matching `rfnWire` on
all matrix/proof input bits and mapping `extValid`, `extSat`, `extLine t` into `RFNVar.ext`. -/
private def resToRfn (n m L : ℕ) :
    ResRFNVar n m (L / (2 * n)) → RFNVar n m L
  | .posInit j i => .pos j i
  | .negInit j i => .neg j i
  | .posLine t i => .proofBit ⟨2 * (t.val * n + i.val), by
      have hdiv : 2 * (L / (2 * n)) * n ≤ L := by
        have := Nat.div_mul_le_self L (2 * n)
        have heq : 2 * (L / (2 * n)) * n = L / (2 * n) * (2 * n) := by ring
        omega
      have ht := matPosIdx_lt t i
      omega⟩
  | .negLine t i => .proofBit ⟨2 * (t.val * n + i.val) + 1, by
      have hdiv : 2 * (L / (2 * n)) * n ≤ L := by
        have := Nat.div_mul_le_self L (2 * n)
        have heq : 2 * (L / (2 * n)) * n = L / (2 * n) * (2 * n) := by ring
        omega
      have ht := matNegIdx_lt t i
      omega⟩
  | .val i => .val i
  | .extValid => .ext 0
  | .extSat => .ext 1
  | .extLine t => .ext (t.val + 2)

private theorem resToRfn_injective (n m L : ℕ) (hn : 0 < n) :
    Function.Injective (resToRfn n m L) := by
  have _ := hn
  have hpair : ∀ (t₁ t₂ : Fin (L / (2 * n))) (i₁ i₂ : Fin n),
      t₁.val * n + i₁.val = t₂.val * n + i₂.val → t₁ = t₂ ∧ i₁ = i₂ := fun t₁ t₂ i₁ i₂ hq => by
    obtain ⟨hq1, hr1⟩ := matPair_div_mod (j := t₁.val) i₁.isLt
    obtain ⟨hq2, hr2⟩ := matPair_div_mod (j := t₂.val) i₂.isLt
    exact ⟨Fin.ext (by rw [← hq1, hq, hq2]), Fin.ext (by rw [← hr1, hq, hr2])⟩
  intro a b h
  cases a <;> cases b <;>
    simp only [resToRfn, RFNVar.pos.injEq, RFNVar.neg.injEq, RFNVar.val.injEq,
      RFNVar.proofBit.injEq, RFNVar.ext.injEq, Fin.mk.injEq, reduceCtorEq] at h <;>
    first
    | rfl
    | omega
    | (rcases h with ⟨rfl, rfl⟩; rfl)
    | (rename_i t₁ i₁ t₂ i₂; obtain ⟨rfl, rfl⟩ := hpair t₁ t₂ i₁ i₂ (by omega); rfl)
    | exact congrArg ResRFNVar.extLine (Fin.ext (by omega))

private theorem val_not_mem_vars_resProofValidFormula {n m s : ℕ} {hs : 0 < s} (i : Fin n) :
    ResRFNVar.val i ∉ (resProofValidFormula n m s hs).atoms := by
  intro hv
  have haux : ∀ (p q p' q' : Fin n → ResRFNVar n m s),
      (∀ j k, p j ≠ .val k) → (∀ j k, q j ≠ .val k) →
      (∀ j k, p' j ≠ .val k) → (∀ j k, q' j ≠ .val k) →
      ResRFNVar.val i ∉ (resSameClause p q p' q').atoms := by
    intro p q p' q' hp hq hp' hq' hmem
    simp only [resSameClause, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
      true_and] at hmem
    obtain ⟨_, ⟨j, rfl⟩, hmem⟩ := hmem
    simp only [Proposition.atoms,
      List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h | h) | (h | h)
    · exact hp j i h.symm
    · exact hp' j i h.symm
    · exact hq j i h.symm
    · exact hq' j i h.symm
  have haux2 : ∀ (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (w : Fin n),
      (∀ j k, pA j ≠ .val k) → (∀ j k, qA j ≠ .val k) →
      (∀ j k, pB j ≠ .val k) → (∀ j k, qB j ≠ .val k) →
      (∀ j k, pC j ≠ .val k) → (∀ j k, qC j ≠ .val k) →
      ResRFNVar.val i ∉ (resIsResolventOf pA qA pB qB pC qC w).atoms := by
    intro pA qA pB qB pC qC w hpA hqA hpB hqB hpC hqC hmem
    simp only [resIsResolventOf, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
      true_and] at hmem
    obtain ⟨_, ⟨j, rfl⟩, hmem⟩ := hmem
    split_ifs at hmem
    · simp only [Proposition.atoms,
        List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (h | h) | (h | h)
      · exact hqA j i h.symm
      · exact hqC j i h.symm
      · exact hpB j i h.symm
      · exact hpC j i h.symm
    · simp only [Proposition.atoms,
        List.mem_append, List.mem_singleton] at hmem
      rcases hmem with ((h | h) | (h | h)) | ((h | h) | (h | h))
      · exact hpA j i h.symm
      · exact hpC j i h.symm
      · exact hqA j i h.symm
      · exact hqC j i h.symm
      · exact hpB j i h.symm
      · exact hpC j i h.symm
      · exact hqB j i h.symm
      · exact hqC j i h.symm
  simp only [resProofValidFormula, Proposition.atoms, List.mem_append] at hv
  rcases hv with hSt | hEm
  · simp only [mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and] at hSt
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hSt
    simp only [resStepValidFormula, Proposition.atoms, List.mem_append, mem_atoms_orList_iff,
      List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at ht
    rcases ht with ⟨_, ⟨j, rfl⟩, hsc⟩ | ⟨_, ⟨a, b, w, rfl⟩, hir⟩
    · exact haux _ _ _ _ (by simp) (by simp) (by simp) (by simp) hsc
    · exact haux2 _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hir
  · simp only [resEmptyLineFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
      true_and] at hEm
    obtain ⟨_, ⟨j, rfl⟩, hEm⟩ := hEm
    simp only [Proposition.atoms, List.append_nil,
      List.mem_append, List.mem_singleton] at hEm
    rcases hEm with h | h <;> cases h

private theorem rfnWire_resInputIdx {n m L g : ℕ} (hn : 0 < n) (hL : 2 * n ≤ L)
    {v : ResRFNVar n m (L / (2 * n))} (hv : v ∈ (resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).atoms) :
    rfnWire (n := n) (m := m) (L := L) (g := g) (.input (resInputIdx n m L hn hL v)) =
      resToRfn n m L v := by
  have hbase := isResBaseVar_of_mem_vars_proofValid hv
  cases v with
  | posInit j i =>
    obtain ⟨hq, hr⟩ := matPair_div_mod (j := j.val) i.isLt
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_castAdd, matPosIdx_lt j i, hn, ↓reduceDIte,
      show (2 * (j.val * n + i.val)) % 2 = 0 by omega,
      show (2 * (j.val * n + i.val)) / 2 = j.val * n + i.val by omega, ↓reduceIte, hq, hr, Fin.eta]
  | negInit j i =>
    obtain ⟨hq, hr⟩ := matPair_div_mod (j := j.val) i.isLt
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_castAdd, matNegIdx_lt j i, hn, ↓reduceDIte,
      show (2 * (j.val * n + i.val) + 1) % 2 ≠ 0 by omega,
      show (2 * (j.val * n + i.val) + 1) / 2 = j.val * n + i.val by omega,
      ↓reduceIte, hq, hr, Fin.eta]
  | posLine t i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_natAdd,
      show ¬ (2 * m * n + 2 * (t.val * n + i.val) < 2 * m * n) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]
  | negLine t i =>
    simp only [resInputIdx, resToRfn, rfnWire, Fin.val_natAdd,
      show ¬ (2 * m * n + (2 * (t.val * n + i.val) + 1) < 2 * m * n) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]
  | val i => exact absurd hv (val_not_mem_vars_resProofValidFormula i)
  | extValid | extSat | extLine _ => cases hbase

private theorem subst_congr_vars {α β : Type*} (ψ : Formula α) (f g : α → Formula β)
    (h : ∀ v ∈ ψ.atoms, f v = g v) : ψ.subst f = ψ.subst g := by
  induction ψ with
  | atom v => exact h v (by simp [Proposition.atoms])
  | falsum => rfl
  | and A B ihA ihB =>
    change Proposition.and _ _ = Proposition.and _ _
    rw [ihA fun v hv => h v (by simp [Proposition.atoms, hv]),
      ihB fun v hv => h v (by simp [Proposition.atoms, hv])]
  | or A B ihA ihB =>
    change Proposition.or _ _ = Proposition.or _ _
    rw [ihA fun v hv => h v (by simp [Proposition.atoms, hv]),
      ihB fun v hv => h v (by simp [Proposition.atoms, hv])]
  | imp A B ihA ihB =>
    change Proposition.imp _ _ = Proposition.imp _ _
    rw [ihA fun v hv => h v (by simp [Proposition.atoms, hv]),
      ihB fun v hv => h v (by simp [Proposition.atoms, hv])]

private theorem subst_comp_var {α β γ : Type*} (ψ : Formula α) (f : α → β) (g : β → Formula γ) :
    (ψ.subst (var ∘ f)).subst g = ψ.subst (g ∘ f) := by
  induction ψ with
  | atom _ => rfl
  | falsum => rfl
  | and _ _ ihA ihB => change Proposition.and _ _ = Proposition.and _ _; rw [ihA, ihB]
  | or _ _ ihA ihB => change Proposition.or _ _ = Proposition.or _ _; rw [ihA, ihB]
  | imp _ _ ihA ihB => change Proposition.imp _ _ = Proposition.imp _ _; rw [ihA, ihB]

/-- **Explicit De Morgan verifier circuit for Resolution**: for `0 < n` and `2 * n ≤ L`, compiles
`resProofValidFormula n m (L / (2 * n))` into a De Morgan circuit on `(mbits, w)` checking that `w`
encodes a valid `L / (2 * n)`-line Resolution refutation of the bit-matrix CNF `mbits`; for
`n = 0, 0 < m` (where every encoded clause is empty), outputs `true`; otherwise outputs `false`. -/
@[expose] def resVerifierCircuit (n m L : ℕ) : Circuit Boolean.signature (2 * m * n + L) 1 :=
  if hn : 0 < n then
    if hL : 2 * n ≤ L then
      compileFormula ((resProofValidFormula n m (L / (2 * n)) (Nat.div_pos hL (by omega))).subst
        (var ∘ resInputIdx n m L hn hL))
    else
      constFalseCircuit (2 * m * n + L)
  else if 0 < m then
    constTrueCircuit (2 * m * n + L)
  else
    constFalseCircuit (2 * m * n + L)

/-- Soundness of `resVerifierCircuit n m L` for all `n, m, L`. -/
theorem resVerifierCircuit_sound (n m L : ℕ) :
    IsSoundVerifierCircuit n m L (resVerifierCircuit n m L) := by
  intro mbits w hacc
  unfold resVerifierCircuit at hacc
  split_ifs at hacc with hn hL hm
  · rw [eval_compileFormula, eval_subst_bool] at hacc
    intro ⟨α, hα⟩
    let s := L / (2 * n)
    have hs : 0 < s := Nat.div_pos hL (by omega)
    let σ : ResRFNVar n m s → Bool := fun
      | .val i => α i.val
      | v => Fin.append mbits w (resInputIdx n m L hn hL v)
    have hPV_true : (resProofValidFormula n m s hs).eval σ = true := by
      have heq : (resProofValidFormula n m s hs).eval σ =
          (resProofValidFormula n m s hs).eval
            (fun v => (var (resInputIdx n m L hn hL v)).eval (Fin.append mbits w)) := by
        refine Proposition.eval_congr fun v hv => ?_
        have hbase := isResBaseVar_of_mem_vars_proofValid hv
        cases v with
        | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ => rfl
        | val i => exact absurd hv (val_not_mem_vars_resProofValidFormula i)
        | extValid | extSat | extLine _ => cases hbase
      rw [heq]; exact hacc
    have hCS_true : (resCnfSatFormula n m s).eval σ = true := by
      let σr : RFNVar n m L → Bool := fun
        | .pos j i => mbits ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩
        | .neg j i => mbits ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩
        | .val i => α i.val
        | _ => false
      have hsat_rfn := eval_cnfSatFormula σr
      have hmbits_eq : (fun idx : Fin (2 * m * n) =>
          let p := idx.val / 2
          if hn' : 0 < n then
            let j : Fin m := ⟨p / n, by
              have h2 : 2 * m * n = 2 * (m * n) := by ring
              have hp : p < m * n := by have := idx.isLt; omega
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let i : Fin n := ⟨p % n, Nat.mod_lt _ hn'⟩
            if idx.val % 2 = 0 then σr (.pos j i) else σr (.neg j i)
          else false) = mbits := by
        funext idx
        simp only [hn, ↓reduceDIte]
        have hq := Nat.div_add_mod (idx.val / 2) n
        have hcomm : (idx.val / 2 / n) * n = n * (idx.val / 2 / n) := Nat.mul_comm _ _
        have h2 := Nat.div_add_mod idx.val 2
        by_cases he : idx.val % 2 = 0
        · simp only [he, ↓reduceIte, σr]
          congr 1; apply Fin.ext; dsimp only; omega
        · simp only [he, ↓reduceIte, σr]
          congr 1; apply Fin.ext; dsimp only; omega
      rw [hmbits_eq] at hsat_rfn
      have hα_agree : (matrixBitsToCNF n m mbits).eval
          (fun v => if hv : v < n then σr (.val ⟨v, hv⟩) else false) =
          (matrixBitsToCNF n m mbits).eval α := by
        simp only [matrixBitsToCNF, CNF.eval, List.all_map]
        refine List.all_congr rfl fun j => ?_
        simp only [Function.comp_def, Clause.eval, List.any_flatMap]
        refine List.any_congr rfl fun i => ?_
        cases mbits ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩ <;>
          cases mbits ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩ <;>
          simp [Literal.eval, i.isLt, σr]
      rw [hα_agree, hα] at hsat_rfn
      have hcs_eq : (resCnfSatFormula n m s).eval σ = (cnfSatFormula n m L).eval σr := by
        simp only [resCnfSatFormula, cnfSatFormula, eval_andList, List.all_map]
        refine List.all_congr rfl fun j => ?_
        simp only [Function.comp_def, resClauseSatOf, clauseSatFormula, eval_orList, List.any_map]
        refine List.any_congr rfl fun i => ?_
        simp only [Proposition.eval_or_bool, Proposition.eval_and_bool,
          Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
          Proposition.eval_atom_bool, σ, σr, resInputIdx, Fin.append_left]
      rw [hcs_eq, hsat_rfn]
    have htaut := eval_rfnResolution_eq_true hs σ
    simp only [rfnResolution, Proposition.eval_imp_bool, Proposition.eval_bot_bool, hPV_true,
      hCS_true] at htaut
    cases htaut
  · have hfalse : (constFalseCircuit (2 * m * n + L)).eval Boolean.interpretation
        (Fin.append mbits w) 0 = false := rfl
    exact Bool.noConfusion (hfalse.symm.trans hacc)
  · intro ⟨α, hα⟩
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [matrixBitsToCNF, CNF.eval, List.all_map, List.all_eq_true, List.mem_finRange,
      true_implies] at hα
    have h0 := hα ⟨0, hm⟩
    simp [Clause.eval] at h0
  · have hfalse : (constFalseCircuit (2 * m * n + L)).eval Boolean.interpretation
        (Fin.append mbits w) 0 = false := rfl
    exact Bool.noConfusion (hfalse.symm.trans hacc)

/-- Polynomial size bound `≤ 120 * (n + m + L + 1) ^ 5 + 1` on `resVerifierCircuit n m L`. -/
theorem resVerifierCircuit_size_le (n m L : ℕ) :
    (resVerifierCircuit n m L).size ≤
      (.C 120 * (.X + 1) ^ 5 + 1 : Polynomial ℕ).eval (n + m + L) := by
  unfold resVerifierCircuit
  split_ifs with hn hL hm
  · have h1 := size_compileFormula_le ((resProofValidFormula n m (L / (2 * n))
      (Nat.div_pos hL (by omega))).subst (var ∘ resInputIdx n m L hn hL))
    have hsub : ((resProofValidFormula n m (L / (2 * n))
        (Nat.div_pos hL (by omega))).subst (var ∘ resInputIdx n m L hn hL)).size =
        (resProofValidFormula n m (L / (2 * n)) (Nat.div_pos hL (by omega))).size := by
      have := proofSize_map_var (f := resInputIdx n m L hn hL)
        [resProofValidFormula n m (L / (2 * n)) (Nat.div_pos hL (by omega))]
      simpa [proofSize_cons, proofSize_nil] using this
    rw [hsub] at h1
    have h2 := size_resProofValidFormula_le n m (L / (2 * n)) (Nat.div_pos hL (by omega))
    have hdiv : L / (2 * n) ≤ L := Nat.div_le_self L (2 * n)
    have harg : n + m + L / (2 * n) + 1 ≤ n + m + L + 1 := by omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have h3 := Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left harg 5)
    omega
  · simp only [constFalseCircuit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; omega
  · simp only [constTrueCircuit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; omega
  · simp only [constFalseCircuit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]; omega

/-- Completeness of `resVerifierCircuit` for `Resolution.proofSystem`: every `Resolution` proof
string `π` admits a polynomial-length witness bitstring `w` accepted by `resVerifierCircuit`. -/
theorem exists_witnessPoly_resVerifierCircuit_complete :
    ∃ witnessPoly : Polynomial ℕ, ∀ (n m : ℕ) (π : List Bool),
      (Resolution.proofSystem π).compact.length = m →
      (∀ v ∈ (Resolution.proofSystem π).compact.vars, v < n) →
      ∃ (L : ℕ) (w : BitString L), L ≤ witnessPoly.eval (n + m + π.length) ∧
        (resVerifierCircuit n m L).eval Boolean.interpretation
          (Fin.append (cnfMatrixBits n m (Resolution.proofSystem π).compact) w) 0 = true := by
  obtain ⟨cL, dL, hLlen⟩ := (Resolution.encProofCert_lines_polyTime
    Resolution.proofCertDecoder.computableInPolyTime).polyBounded_length.exists_le
  let qLine : Polynomial ℕ := .C cL * (.X + 1) ^ dL + 1
  refine ⟨2 * .X * qLine, fun n m π hlen hvars => ?_⟩
  let φ : CNF ℕ := Resolution.proofSystem π
  have hex : ∃ ls : List (Clause ℕ), φ.IsProof ls ∧ [] ∈ ls ∧
      ls.length ≤ qLine.eval π.length := by
    let cert := Resolution.proofCertDecoder.decode π
    have hφ_eq : φ = Resolution.evalCert cert := Resolution.proofSystem_apply π
    rw [hφ_eq, Resolution.evalCert]
    split_ifs with hck
    · obtain ⟨hpf, hnil⟩ := Resolution.isProof_of_checkCert hck
      refine ⟨(cert.lines.map Resolution.ResLine.clause).reverse, hpf, hnil, ?_⟩
      have hs : ((cert.lines.map Resolution.ResLine.clause).reverse).length ≤
          (encList Resolution.encResLine cert.lines).length := by
        simp only [List.length_reverse, List.length_map]
        exact length_le_length_encList Resolution.encResLine cert.lines
      have hL' : (encList Resolution.encResLine cert.lines).length ≤ cL * (π.length + 1) ^ dL := by
        simpa [cert, encBits_apply] using hLlen π
      simp only [qLine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      exact hs.trans (hL'.trans (Nat.le_succ _))
    · refine ⟨[[]], CNF.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, ?_⟩
      simp only [List.length_singleton, qLine, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      omega
  obtain ⟨ls, hpf, hnil, hls_le⟩ := hex
  have hcomp : φ.compact.IsProof (ls.map (Clause.relabel φ.vars.idxOf)) := isProof_compact hpf
  have hnil_comp : [] ∈ ls.map (Clause.relabel φ.vars.idxOf) := List.mem_map.2 ⟨[], hnil, rfl⟩
  obtain ⟨ls', hpf', hlen'⟩ := exists_isProof_cons_nil hcomp hnil_comp
  rw [List.length_map] at hlen'
  by_cases hn : 0 < n
  · let fwd : List (Clause ℕ) := ([] :: ls').reverse
    let s : ℕ := fwd.length
    have hs : 0 < s := by simp [s, fwd]
    have hs_le : s ≤ qLine.eval π.length := by
      have : s ≤ ls.length := by simpa [s, fwd] using hlen'
      exact this.trans hls_le
    let Lw : ℕ := 2 * s * n
    have hLw_ge : 2 * n ≤ Lw := by
      have : 2 * 1 * n ≤ 2 * s * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hs)
      simpa using this
    have hLw_div : Lw / (2 * n) = s := by
      have heq : Lw = s * (2 * n) := by dsimp only [Lw]; ring
      rw [heq, Nat.mul_div_cancel _ (by omega)]
    let w : BitString Lw := fun idx =>
      let p := idx.val / 2
      let t := p / n
      let i := p % n
      let b := idx.val % 2 == 0
      decide ((i, b) ∈ fwd.getD t [])
    refine ⟨Lw, w, ?_, ?_⟩
    · have hmono : qLine.eval π.length ≤ qLine.eval (n + m + π.length) :=
        qLine.eval_mono (by omega)
      have h1 : 2 * n * s ≤ 2 * (n + m + π.length) * qLine.eval (n + m + π.length) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (hs_le.trans hmono)
      have h2 : Lw = 2 * n * s := by dsimp only [Lw]; ring
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega
    · simp only [resVerifierCircuit, hn, hLw_ge, ↓reduceDIte, eval_compileFormula, eval_subst_bool]
      have heval := eval_resProofValidFormula_of_isProof (n := n) (m := m) hlen hvars hpf'
      dsimp only [fwd, s] at heval ⊢
      have hstep : ∀ (s' : ℕ) (hs' : 0 < s') (heqs : Lw / (2 * n) = s')
          (fIn : ResRFNVar n m s' → Fin (2 * m * n + Lw)),
          (∀ j i, fIn (.posInit j i) = Fin.castAdd Lw ⟨2 * (j.val * n + i.val), matPosIdx_lt j i⟩) →
          (∀ j i, fIn (.negInit j i) =
            Fin.castAdd Lw ⟨2 * (j.val * n + i.val) + 1, matNegIdx_lt j i⟩) →
          (∀ (t : Fin s') (i : Fin n),
            (fIn (.posLine t i)).val = 2 * m * n + 2 * (t.val * n + i.val)) →
          (∀ (t : Fin s') (i : Fin n),
            (fIn (.negLine t i)).val = 2 * m * n + (2 * (t.val * n + i.val) + 1)) →
          (resProofValidFormula n m s' hs').eval
            (fun v => (var (fIn v)).eval (Fin.append (cnfMatrixBits n m φ.compact) w)) = true := by
        intro s' hs' heqs fIn hpi hni hpl hnl
        have hs_eq : s' = fwd.length := heqs.symm.trans hLw_div
        subst hs_eq
        rw [← heval]
        refine Proposition.eval_congr fun v hv => ?_
        have hbase := isResBaseVar_of_mem_vars_proofValid hv
        cases v with
        | posInit j i =>
          simpa only [Proposition.eval_atom_bool, hpi, Fin.append_left, φ] using
            cnfMatrixBits_pos φ.compact j i
        | negInit j i =>
          simpa only [Proposition.eval_atom_bool, hni, Fin.append_left, φ] using
            cnfMatrixBits_neg φ.compact j i
        | posLine t i =>
          have hfi : fIn (.posLine t i) =
              Fin.natAdd (2 * m * n) ⟨2 * (t.val * n + i.val), by
                have := matPosIdx_lt t i; dsimp only [Lw, s]; omega⟩ := Fin.ext (hpl t i)
          simp only [Proposition.eval_atom_bool, hfi, Fin.append_right, w]
          exact cnfMatrixBits_pos (n := n) (m := s) fwd t i
        | negLine t i =>
          have hfi : fIn (.negLine t i) =
              Fin.natAdd (2 * m * n) ⟨2 * (t.val * n + i.val) + 1, by
                have := matNegIdx_lt t i; dsimp only [Lw, s]; omega⟩ := Fin.ext (hnl t i)
          simp only [Proposition.eval_atom_bool, hfi, Fin.append_right, w]
          exact cnfMatrixBits_neg (n := n) (m := s) fwd t i
        | val i => exact absurd hv (val_not_mem_vars_resProofValidFormula i)
        | extValid | extSat | extLine _ => cases hbase
      exact hstep (Lw / (2 * n)) (Nat.div_pos hLw_ge (by omega)) rfl (resInputIdx n m Lw hn hLw_ge)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => by simp [resInputIdx]) (fun _ _ => by simp [resInputIdx])
  · have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : φ.compact = [] := List.eq_nil_of_length_eq_zero (hlen.trans (by omega))
      have hnsat := (hpf'.derives List.mem_cons_self).not_satisfiable
      exact hnsat ⟨fun _ => false, by simp [hm0]⟩
    refine ⟨0, Fin.elim0, Nat.zero_le _, ?_⟩
    simp only [resVerifierCircuit, hn, hm_pos, ↓reduceDIte, ↓reduceIte]
    rfl

/-- **Explicit sound polynomial-size verifier circuit family for `Resolution.proofSystem`**:
compiles `resProofValidFormula` into a De Morgan circuit family whose witness length is polynomial
in `n + m + |π|` and whose circuit size is bounded by `120 * (n + m + L + 1) ^ 5 + 1`. -/
@[expose] noncomputable def resVerifierCircuitFamily :
    VerifierCircuitFamily Resolution.proofSystem where
  circuit := resVerifierCircuit
  sizePoly := .C 120 * (.X + 1) ^ 5 + 1
  witnessPoly := Classical.choose exists_witnessPoly_resVerifierCircuit_complete
  size_le := resVerifierCircuit_size_le
  sound := resVerifierCircuit_sound
  complete := Classical.choose_spec exists_witnessPoly_resVerifierCircuit_complete

/-- **Explicit polynomial-size `EF` reflection for `resVerifierCircuitFamily`**: proves
`HasPolyReflection resVerifierCircuitFamily` directly by composing the `Frege` circuit-equivalence
bridge (`exists_frege_circuitExt_imp_compileFormula`) with the explicit polynomial-size `EF` proof
of `RFN(Resolution)` (`derivableInSize_rfnResolution`). -/
theorem hasPolyReflection_resVerifierCircuitFamily :
    HasPolyReflection resVerifierCircuitFamily := by
  obtain ⟨Crfn, hCrfn⟩ := derivableInSize_rfnResolution
  obtain ⟨Ccmp, hCcmp⟩ := exists_frege_circuitExt_imp_compileFormula
  obtain ⟨Cext, hCext⟩ := exists_frege_ext_gate_expected
  obtain ⟨Ccf, hCcf⟩ := frege_schema_size (k := 3)
    (imp (imp (var 0) (Formula.iff (var 1) ⊥)) (imp (var 0) (imp (var 1) (imp (var 2) ⊥))))
    (fun σ => by
      simp only [Formula.iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_bot_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  obtain ⟨Cct, hCct⟩ := frege_schema_size (k := 3)
    (imp (var 0) (imp (var 1) (imp (.and ⊥ (var 2)) ⊥)))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool,
        Proposition.eval_bot_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl)
  obtain ⟨Ccomp, hCcomp⟩ := frege_schema_size (k := 4)
    (imp (imp (var 0) (imp (var 1) (var 2)))
      (imp (imp (var 2) (imp (var 3) ⊥))
        (imp (var 0) (imp (var 1) (imp (var 3) ⊥)))))
    (fun σ => by
      simp only [Proposition.eval_imp_bool, Proposition.eval_bot_bool,
        Proposition.eval_atom_bool]
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl)
  let Cbig : ℕ := Crfn + 300000 * Ccmp + 3000 * Ccomp + 50 * Ccf + 50 * Cct + 100 * Cext + 20000
  refine ⟨.C Cbig * (.X + 1) ^ 15, fun n m L => ?_⟩
  let N := n + m + L + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  have hN1_15 : 1 ≤ N ^ 15 := Nat.one_le_pow _ _ hN1
  have hN2_15 : N ^ 2 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hN5_15 : N ^ 5 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hN8_15 : N ^ 8 ≤ N ^ 15 := Nat.pow_le_pow_right hN1 (by omega)
  have hpoly_eq : (.C Cbig * (.X + 1) ^ 15 : Polynomial ℕ).eval (n + m + L) = Cbig * N ^ 15 := by
    simp [N]
  rw [hpoly_eq]
  change DerivableInSize ([] : List (Formula (RFNVar n m L)))
    (rfnFormula (resVerifierCircuit n m L)) (Cbig * N ^ 15)
  have hCS_sz : (cnfSatFormula n m L).size ≤ 30 * N ^ 2 := by
    have h1 := size_andList_le ((List.finRange m).map (clauseSatFormula (n := n) (m := m) (L := L)))
    have h2 := proofSize_le_mul_length
      ((List.finRange m).map (clauseSatFormula (n := n) (m := m) (L := L))) (12 * n + 1)
      (fun φ hφ => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
        have h3 := size_orList_le ((List.finRange n).map fun i : Fin n =>
          Proposition.or (.and (var (RFNVar.pos (L := L) j i)) (var (.val i)))
            (.and (var (.neg j i)) (Proposition.neg (var (.val i)))))
        have h4 := proofSize_le_mul_length ((List.finRange n).map fun i : Fin n =>
          Proposition.or (.and (var (RFNVar.pos (L := L) j i)) (var (.val i)))
            (.and (var (.neg j i)) (Proposition.neg (var (.val i))))) 9
          (fun ψ hψ => by
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 hψ
            simp [Proposition.size])
        simp only [List.length_map, List.length_finRange] at h3 h4
        change (orList _).size ≤ 12 * n + 1
        omega)
    simp only [List.length_map, List.length_finRange] at h1 h2
    have hmn : m * (12 * n + 1) + m + 3 ≤ 30 * N ^ 2 := by
      have hmN : m ≤ N := by dsimp only [N]; omega
      have hnN : n ≤ N := by dsimp only [N]; omega
      clear * - hmN hnN hN1
      nlinarith
    change (andList _).size ≤ 30 * N ^ 2
    omega
  have hconstFalse : ∀ (V : Circuit Boolean.signature (2 * m * n + L) 1),
      V = constFalseCircuit (2 * m * n + L) →
      DerivableInSize ([] : List (Formula (RFNVar n m L))) (rfnFormula V) (Cbig * N ^ 15) := by
    intro V hV
    subst hV
    let pF : Program Boolean.signature (2 * m * n + L) (0 + 1) :=
      Program.empty.gate ⟨.const false, Fin.elim0⟩
    let wF : Wire (2 * m * n + L) (0 + 1) → RFNVar n m L := rfnWire
    let HF := andList (circuitExtLines wF pF)
    let outF : Formula (RFNVar n m L) := var (wF (.gate (Fin.last 0)))
    obtain ⟨Lext, hLext, hmext, hszext⟩ := hCext
      (.empty : Program Boolean.signature (2 * m * n + L) 0)
      ⟨.const false, Fin.elim0⟩ pF wF le_rfl (.refl _) ⊥
      (fun σ => by simp [eval_gateFormula, Boolean.interpretation])
      (fun u hu => by simp [Proposition.atoms] at hu) (by simp [Proposition.size])
    change imp HF (Formula.iff outF ⊥) ∈ Lext at hmext
    have hHF_sz : HF.size ≤ 20 := by
      have h1 := size_andList_le (circuitExtLines wF pF)
      have h2 := proofSize_circuitExtLines_le wF pF
      rw [length_circuitExtLines] at h1
      change (andList _).size ≤ 20; omega
    obtain ⟨Lf, hLf, hmf, hszf⟩ := hCcf [] ![HF, outF, cnfSatFormula n m L] (30 * N ^ 2)
      (fun i => by
        fin_cases i
        · exact hHF_sz.trans (by clear * - hN2; omega)
        · change outF.size ≤ 30 * N ^ 2
          have : outF.size = 1 := rfl
          clear * - this hN2; omega
        · exact hCS_sz)
    have hmf' : imp (imp HF (Formula.iff outF ⊥))
        (imp HF (imp outF (imp (cnfSatFormula n m L) ⊥))) ∈ Lf := hmf
    have hfin := (hLext.append hLf).mp (List.mem_append_right _ hmext) (List.mem_append_left _ hmf')
    refine ⟨_, hfin.toEF _, List.mem_cons_self, ?_⟩
    have h1 : proofSize Lf ≤ 50 * Ccf * N ^ 15 := by
      have h2 : max 1 (30 * N ^ 2) ≤ 50 * N ^ 15 :=
        Nat.max_le.2 ⟨by omega, by clear * - hN2_15 hN1_15; omega⟩
      exact hszf.trans ((Nat.mul_le_mul_left Ccf h2).trans (by ring_nf; exact le_rfl))
    have h2 : proofSize Lext ≤ 100 * Cext * N ^ 15 := by
      have h3 : (1 + 1) * (HF.size + 1) ≤ 100 * N ^ 15 := by clear * - hHF_sz hN1_15; omega
      exact hszext.trans (by
        rw [mul_assoc]
        exact (Nat.mul_le_mul_left Cext h3).trans (by ring_nf; exact le_rfl))
    have h3 : (imp HF (imp outF (imp (cnfSatFormula n m L) ⊥))).size ≤ 1000 * N ^ 15 := by
      have hCS' : (cnfSatFormula n m L).size ≤ 30 * N ^ 15 :=
        hCS_sz.trans (Nat.mul_le_mul_left 30 hN2_15)
      simp only [Proposition.size, outF]; clear * - hHF_sz hCS' hN1_15; omega
    have htot : 50 * Ccf * N ^ 15 + 100 * Cext * N ^ 15 + 1000 * N ^ 15 ≤ Cbig * N ^ 15 := by
      generalize N ^ 15 = P
      have heq : 50 * Ccf * P + 100 * Cext * P + 1000 * P = (50 * Ccf + 100 * Cext + 1000) * P := by
        ring
      rw [heq]; exact Nat.mul_le_mul_right P (by dsimp only [Cbig]; omega)
    simp only [proofSize_cons, proofSize_append]
    clear * - h1 h2 h3 htot
    omega
  unfold resVerifierCircuit
  split_ifs with hn hL hm
  · -- Main case: `0 < n` and `2 * n ≤ L`, `s = L / (2 * n) > 0`
    let s := L / (2 * n)
    have hs : 0 < s := Nat.div_pos hL (by omega)
    let ψ_in : Formula (Fin (2 * m * n + L)) :=
      (resProofValidFormula n m s hs).subst (var ∘ resInputIdx n m L hn hL)
    let V := compileFormula ψ_in
    let w : Wire (2 * m * n + L) V.size → RFNVar n m L := rfnWire
    obtain ⟨Lcmp, hLcmp, hmCmp, hszCmp⟩ := hCcmp ψ_in w
    obtain ⟨Lrfn, hLrfn, hmRfn, hszRfn⟩ := hCrfn n m s hs
    let fMap := resToRfn n m L
    let fMap' : ResRFNVar n m s → RFNVar n m L := fun v =>
      if v ∈ (rfnResolution n m s hs).atoms then fMap v else .ext (v.toNat + 10)
    have hfMap_not_ext : ∀ v ∈ (rfnResolution n m s hs).atoms, ∀ k : ℕ, fMap v ≠ .ext k := by
      intro v hv k heq
      have hbase : isResBaseVar v = true := by
        simp only [rfnResolution, Proposition.atoms, List.append_nil,
          List.mem_append] at hv
        exact hv.elim (isResBaseVar_of_mem_vars_proofValid (hs := hs))
          isResBaseVar_of_mem_vars_cnfSat
      cases v with
      | posInit _ _ | negInit _ _ | posLine _ _ | negLine _ _ | val _ =>
        simp only [fMap, resToRfn] at heq; cases heq
      | extValid | extSat | extLine _ => cases hbase
    have hfInj' : Function.Injective fMap' := by
      intro a b h
      by_cases ha : a ∈ (rfnResolution n m s hs).atoms <;>
        by_cases hb : b ∈ (rfnResolution n m s hs).atoms
      · simp only [fMap', ha, hb, ↓reduceIte] at h
        exact resToRfn_injective n m L hn h
      · simp only [fMap', ha, hb, ↓reduceIte] at h
        exact absurd h (hfMap_not_ext a ha _)
      · simp only [fMap', ha, hb, ↓reduceIte] at h
        exact absurd h.symm (hfMap_not_ext b hb _)
      · simp only [fMap', ha, hb, ↓reduceIte, RFNVar.ext.injEq] at h
        exact ResRFNVar.toNat_injective (by omega)
    have hrfnWire_not_ext : ∀ (u : Wire (2 * m * n + L) V.size) (k : ℕ), w u ≠ .ext k := by
      intro u k heq
      cases u with
      | gate _ => simp only [w, rfnWire] at heq; cases heq
      | input idx =>
        simp only [w, rfnWire] at heq
        by_cases hlt : idx.val < 2 * m * n
        · simp only [hlt, hn, ↓reduceDIte] at heq
          split_ifs at heq
        · simp only [hlt, ↓reduceDIte] at heq; cases heq
    have hext_not_rfnV : ∀ k : ℕ, RFNVar.ext k ∉ (rfnFormula V).atoms := by
      intro k hk
      simp only [rfnFormula, Proposition.atoms, List.append_nil,
        List.mem_append, mem_atoms_andList_iff, List.mem_singleton] at hk
      rcases hk with ⟨χ, hχ, hχk⟩ | hkOut | hkCS
      · have hrange : ∀ {g : ℕ} (p : Program Boolean.signature (2 * m * n + L) g)
            (w' : Wire (2 * m * n + L) g → RFNVar n m L),
            (∀ u, w' u ≠ .ext k) → ∀ ψ ∈ circuitExtLines w' p, RFNVar.ext k ∉ ψ.atoms := by
          intro g p
          induction p with
          | empty => intro _ _ ψ hψ; rw [circuitExtLines_empty] at hψ; cases hψ
          | gate q line ih =>
            intro w' hw' ψ hψ
            rw [circuitExtLines_gate] at hψ
            rcases List.mem_cons.1 hψ with rfl | hψ'
            · intro hmem
              rcases mem_atoms_iff.1 hmem with h1 | h2
              · simp only [Proposition.atoms, List.mem_singleton] at h1
                exact hw' _ h1.symm
              · obtain ⟨a, ha⟩ := mem_atoms_gateFormula h2
                exact hw' _ ha.symm
            · exact ih (w' ∘ Wire.castSucc) (fun u => hw' _) ψ hψ'
        exact hrange V.program w (fun u => hrfnWire_not_ext u k) χ hχ hχk
      · exact hrfnWire_not_ext (V.outputs 0) k hkOut.symm
      · simp only [cnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
          true_and] at hkCS
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hkCS
        simp only [clauseSatFormula, mem_atoms_orList_iff, List.mem_map, List.mem_finRange,
          true_and] at hj
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hj
        simp only [Proposition.atoms, List.append_nil, List.mem_append,
          List.mem_singleton] at hi
        rcases hi with (h | h) | (h | h) <;> cases h
    have hLrfn_tgt : IsProof [] (rfnFormula V) (Lrfn.map (Proposition.subst (var ∘ fMap'))) := by
      have hmem_var : ∀ (ψ : Formula (ResRFNVar n m s)) (v : ResRFNVar n m s),
          fMap' v ∈ (ψ.subst (var ∘ fMap')).atoms → v ∈ ψ.atoms := by
        intro ψ v hv
        rw [mem_atoms_subst_iff] at hv
        obtain ⟨a, ha, hva⟩ := hv
        simp only [Function.comp_apply, Proposition.atoms, List.mem_singleton] at hva
        exact hfInj' hva ▸ ha
      clear hmRfn hszRfn
      induction hLrfn with
      | nil => exact .nil
      | hyp _ hψ _ => cases hψ
      | ax _ hax ih => exact ih.ax (isAxiom_subst _ hax)
      | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      | @ext L₀ v ψ _ hvψ _ hvtgt hvL ih =>
        simp only [List.map_cons, subst_iff]
        refine ih.ext (fun h => hvψ (hmem_var ψ v h)) (by simp) ?_ ?_
        · simp only [fMap', hvtgt, ↓reduceIte]
          exact hext_not_rfnV _
        · intro χ' hχ' h
          obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
          exact hvL χ hχ (hmem_var χ v h)
    have hPV_map : ψ_in.subst (var ∘ fun i => w (.input i)) =
        (resProofValidFormula n m s hs).subst (var ∘ fMap) := by
      dsimp only [ψ_in]
      rw [subst_comp_var]
      exact subst_congr_vars _ _ _ fun v hv => by
        simp only [Function.comp_apply, w, rfnWire_resInputIdx hn hL hv, fMap]
    have hCS_map : (resCnfSatFormula n m s).subst (var ∘ fMap) = cnfSatFormula n m L := by
      simp only [resCnfSatFormula, cnfSatFormula, subst_andList, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [resClauseSatOf, clauseSatFormula, subst_orList, List.map_map, Function.comp_def]
      rfl
    have hRfn_tgt : (rfnResolution n m s hs).subst (var ∘ fMap') =
        imp ((resProofValidFormula n m s hs).subst (var ∘ fMap)) (imp (cnfSatFormula n m L) ⊥) := by
      have heq : (rfnResolution n m s hs).subst (var ∘ fMap') =
          (rfnResolution n m s hs).subst (var ∘ fMap) :=
        subst_congr_vars _ _ _ fun v hv => by simp only [Function.comp_apply, fMap', hv, ↓reduceIte]
      rw [heq]
      change imp ((resProofValidFormula n m s hs).subst (var ∘ fMap))
        (imp ((resCnfSatFormula n m s).subst (var ∘ fMap)) ⊥) = _
      rw [hCS_map]
    have hmRfn_map : imp ((resProofValidFormula n m s hs).subst (var ∘ fMap))
        (imp (cnfSatFormula n m L) ⊥) ∈ Lrfn.map (Proposition.subst (var ∘ fMap')) := by
      rw [← hRfn_tgt]
      exact List.mem_map_of_mem hmRfn
    rw [hPV_map] at hmCmp
    let H := andList (circuitExtLines w V.program)
    let outA : Formula (RFNVar n m L) := var (w (V.outputs 0))
    let PV_m : Formula (RFNVar n m L) := (resProofValidFormula n m s hs).subst (var ∘ fMap)
    let CS_m : Formula (RFNVar n m L) := cnfSatFormula n m L
    have hs_le : s ≤ L := Nat.div_le_self L (2 * n)
    have hNs : n + m + s + 1 ≤ N := by dsimp only [N]; omega
    have hPV_sz : PV_m.size ≤ 60 * N ^ 5 := by
      have h1 : PV_m.size = (resProofValidFormula n m s hs).size := by
        have := proofSize_map_var (f := fMap) [resProofValidFormula n m s hs]
        simpa [PV_m, proofSize_cons, proofSize_nil] using this
      rw [h1]
      exact (size_resProofValidFormula_le n m s hs).trans
        (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left hNs 5))
    have hψ_sz : ψ_in.size = (resProofValidFormula n m s hs).size := by
      have := proofSize_map_var (f := resInputIdx n m L hn hL) [resProofValidFormula n m s hs]
      simpa [ψ_in, proofSize_cons, proofSize_nil] using this
    have hV_sz : V.size ≤ 120 * N ^ 5 := by
      have h1 := size_compileFormula_le ψ_in
      rw [hψ_sz] at h1
      have h2 := (size_resProofValidFormula_le n m s hs).trans
        (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left hNs 5))
      dsimp only [V]
      clear * - h1 h2
      omega
    have hH_sz : H.size ≤ 1500 * N ^ 5 := by
      have h1 := size_andList_le (circuitExtLines w V.program)
      have h2 := proofSize_circuitExtLines_le w V.program
      rw [length_circuitExtLines] at h1
      have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
      change (andList (circuitExtLines w V.program)).size ≤ 1500 * N ^ 5
      clear * - h1 h2 hV_sz h1N5
      omega
    let Mcomp := 1500 * N ^ 5
    have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
    obtain ⟨Lco, hLco, hmCo, hszCo⟩ := hCcomp [] ![H, outA, PV_m, CS_m] Mcomp (fun i => by
      fin_cases i
      · exact hH_sz
      · change outA.size ≤ Mcomp
        have : outA.size = 1 := rfl
        dsimp only [Mcomp]; clear * - this h1N5; omega
      · exact hPV_sz.trans (by dsimp only [Mcomp]; omega)
      · have h30 : 30 * N ^ 2 ≤ 1500 * N ^ 5 := by
          have : 30 * N ^ 2 ≤ 30 * N ^ 5 :=
            Nat.mul_le_mul_left 30 (Nat.pow_le_pow_right hN1 (by omega))
          omega
        exact hCS_sz.trans h30)
    have hmCo' : imp (imp H (imp outA PV_m))
        (imp (imp PV_m (imp CS_m ⊥)) (imp H (imp outA (imp CS_m ⊥)))) ∈ Lco := hmCo
    let M_fr := Lco ++ Lcmp
    have hM_fr : Frege.IsProof ([] ++ []) M_fr := hLcmp.append hLco
    obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ := EF.IsProof.cut_frege hM_fr hLrfn_tgt (by simp)
    have hmp1 := hM'.mp (hM'_mem _ (List.mem_append_right _ hmCmp))
      (hM'_mem _ (List.mem_append_left _ hmCo'))
    have hmp2 := hmp1.mp (List.mem_cons_of_mem _ (List.mem_append_right _ hmRfn_map))
      List.mem_cons_self
    refine ⟨_, hmp2, List.mem_cons_self, ?_⟩
    have hLrfn_le : proofSize (Lrfn.map (Proposition.subst (var ∘ fMap'))) ≤ Crfn * N ^ 15 := by
      rw [proofSize_map_var]
      exact hszRfn.trans (Nat.mul_le_mul_left Crfn
        ((Nat.pow_le_pow_left hNs 8).trans hN8_15))
    have hLcmp_le : proofSize Lcmp ≤ 300000 * Ccmp * N ^ 15 := by
      have h1 : ψ_in.size + 1 ≤ 61 * N ^ 5 := by
        rw [hψ_sz]
        have h2 := (size_resProofValidFormula_le n m s hs).trans
          (Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left hNs 5))
        omega
      have hcube : (ψ_in.size + 1) ^ 3 ≤ 300000 * N ^ 15 := by
        have h61 : (61 * N ^ 5) ^ 3 = 226981 * N ^ 15 := by
          rw [mul_pow, ← pow_mul]; rfl
        have hle := (Nat.pow_le_pow_left h1 3).trans h61.le
        exact hle.trans (Nat.mul_le_mul_right _ (by omega))
      have hmul : Ccmp * (300000 * N ^ 15) = 300000 * Ccmp * N ^ 15 := by
        rw [← mul_assoc, Nat.mul_comm Ccmp 300000]
      exact (hszCmp.trans (Nat.mul_le_mul_left Ccmp hcube)).trans hmul.le
    have hLco_le : proofSize Lco ≤ 3000 * Ccomp * N ^ 15 := by
      have h1 : max 1 Mcomp ≤ 3000 * N ^ 15 :=
        Nat.max_le.2 ⟨by omega, by dsimp only [Mcomp]; clear * - hN5_15 hN1_15; omega⟩
      have hmul : Ccomp * (3000 * N ^ 15) = 3000 * Ccomp * N ^ 15 := by
        rw [← mul_assoc, Nat.mul_comm Ccomp 3000]
      exact (hszCo.trans (Nat.mul_le_mul_left Ccomp h1)).trans hmul.le
    have hM'_le : proofSize M' ≤ proofSize Lco + proofSize Lcmp := by
      calc proofSize M' ≤ proofSize M_fr := hM'_sz
        _ = proofSize Lco + proofSize Lcmp := proofSize_append _ _
    have hhead : (imp (imp PV_m (imp CS_m ⊥)) (imp H (imp outA (imp CS_m ⊥)))).size +
        (imp H (imp outA (imp CS_m ⊥))).size ≤ 20000 * N ^ 15 := by
      have hCS_le' : CS_m.size ≤ 30 * N ^ 15 := hCS_sz.trans (Nat.mul_le_mul_left 30 hN2_15)
      have hPV_le' : PV_m.size ≤ 60 * N ^ 15 := hPV_sz.trans (Nat.mul_le_mul_left 60 hN5_15)
      have hH_le' : H.size ≤ 1500 * N ^ 15 := hH_sz.trans (Nat.mul_le_mul_left 1500 hN5_15)
      simp only [Proposition.size, outA]
      clear * - hCS_le' hPV_le' hH_le' hN1_15
      omega
    have htot : Crfn * N ^ 15 + 300000 * Ccmp * N ^ 15 + 3000 * Ccomp * N ^ 15 + 20000 * N ^ 15 ≤
        Cbig * N ^ 15 := by
      generalize N ^ 15 = P
      have h1 : Crfn * P + 300000 * Ccmp * P + 3000 * Ccomp * P + 20000 * P =
          (Crfn + 300000 * Ccmp + 3000 * Ccomp + 20000) * P := by ring
      rw [h1]
      exact Nat.mul_le_mul_right P (by dsimp only [Cbig]; omega)
    simp only [proofSize_cons, proofSize_append]
    clear * - hM'_le hLrfn_le hLcmp_le hLco_le hhead htot
    omega
  · exact hconstFalse _ rfl
  · -- Case `n = 0, 0 < m`: `cnfSatFormula 0 m L` starts with `⊥`
    let V := constTrueCircuit (2 * m * n + L)
    have hn0 : n = 0 := by omega
    let H := andList (circuitExtLines (rfnWire (n := n) (m := m) (L := L) (g := V.size)) V.program)
    let outA : Formula (RFNVar n m L) := var (rfnWire (V.outputs 0))
    let tailIdx : List (Fin m) := (List.finRange (m - 1)).map fun j : Fin (m - 1) =>
      ⟨j.val + 1, by omega⟩
    let tailCS := andList (tailIdx.map (clauseSatFormula (n := n) (m := m) (L := L)))
    have hCS_eq : cnfSatFormula n m L = .and ⊥ tailCS := by
      have hfr : List.finRange m = ⟨0, hm⟩ :: tailIdx := by
        apply List.ext_getElem (by simp [tailIdx]; omega)
        intro k hk1 hk2
        cases k with
        | zero => simp
        | succ k => simp [tailIdx]
      have hcl0 : clauseSatFormula (n := n) (m := m) (L := L) ⟨0, hm⟩ = ⊥ := by
        subst hn0; simp [clauseSatFormula, orList]
      simp only [cnfSatFormula, hfr, List.map_cons, andList, hcl0, tailCS]
    have htail_sz : tailCS.size ≤ 30 * N ^ 2 := by
      have : (cnfSatFormula n m L).size = 1 + tailCS.size + 1 := by
        rw [hCS_eq]; simp [Proposition.size]
      omega
    have hH_sz : H.size ≤ 20 := by
      have h1 := size_andList_le (circuitExtLines
        (rfnWire (n := n) (m := m) (L := L) (g := V.size)) V.program)
      have h2 := proofSize_circuitExtLines_le
        (rfnWire (n := n) (m := m) (L := L) (g := V.size)) V.program
      rw [length_circuitExtLines] at h1
      have hV1 : V.size = 1 := rfl
      change (andList _).size ≤ 20
      clear * - h1 h2 hV1
      omega
    obtain ⟨Lt, hLt, hmt, hszt⟩ := hCct [] ![H, outA, tailCS] (30 * N ^ 2) (fun i => by
      fin_cases i
      · exact hH_sz.trans (by clear * - hN2; omega)
      · change outA.size ≤ 30 * N ^ 2
        have : outA.size = 1 := rfl
        clear * - this hN2; omega
      · exact htail_sz)
    refine ⟨Lt, hLt.toEF _, ?_, ?_⟩
    · have htarget : imp H (imp outA (imp (.and ⊥ tailCS) ⊥)) = rfnFormula V := by
        simp [rfnFormula, H, outA, hCS_eq, tailCS]
      rw [← htarget]
      exact hmt
    · have h1 : Cct * max 1 (30 * N ^ 2) ≤ 50 * Cct * N ^ 15 := by
        have h2 : max 1 (30 * N ^ 2) ≤ 50 * N ^ 15 :=
          Nat.max_le.2 ⟨by omega, by clear * - hN2_15 hN1_15; omega⟩
        exact (Nat.mul_le_mul_left Cct h2).trans (by ring_nf; exact le_rfl)
      have h3 : 50 * Cct * N ^ 15 ≤ Cbig * N ^ 15 :=
        Nat.mul_le_mul_right _ (by dsimp only [Cbig]; omega)
      exact hszt.trans (h1.trans h3)
  · exact hconstFalse _ rfl

/-- **Extended Frege simulates Resolution via propositional reflection**:
`EF.proofSystem.Simulates Resolution.proofSystem`, derived directly from the general
reflection-implies-simulation theorem (`proofSystem_simulates_of_hasPolyReflection`) instantiated on
`resVerifierCircuitFamily` and `hasPolyReflection_resVerifierCircuitFamily`. -/
theorem proofSystem_simulates_resolution :
    EF.proofSystem.Simulates Resolution.proofSystem :=
  proofSystem_simulates_of_hasPolyReflection resVerifierCircuitFamily
    hasPolyReflection_resVerifierCircuitFamily

end EF

end Cslib.Logic.PL

namespace Cslib.Complexity.ProofSystem

open Cslib.Logic.PL

/-- **Contrapositive barrier**: if no optimal Cook–Reckhow proof system for `UNSAT` exists
[KrajicekPudlak1989], then there exists a Cook–Reckhow proof system
`P : ProofSystem encCNF UNSAT` whose reflection principle requires superpolynomial `EF` proofs
with respect to every sound verifier circuit family for `P`. -/
theorem exists_proofSystem_not_hasPolyReflection_of_not_exists_isOptimal
    (hNoOpt : ¬∃ P : ProofSystem encCNF UNSAT, P.IsOptimal) :
    ∃ P : ProofSystem encCNF UNSAT, ∀ V : EF.VerifierCircuitFamily P, ¬ EF.HasPolyReflection V := by
  by_contra h
  push Not at h
  exact hNoOpt ⟨EF.proofSystem, EF.proofSystem_isOptimal_of_forall_hasPolyReflection h⟩

end Cslib.Complexity.ProofSystem
