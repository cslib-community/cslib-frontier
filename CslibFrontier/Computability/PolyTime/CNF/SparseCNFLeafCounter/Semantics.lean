/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.GenericRAM.Native.ExhaustiveCountFallback
public import CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch
public import CslibFrontier.Computability.PolyTime.CNF.GreedyParityContext
public import CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
public import CslibFrontier.Logics.Propositional.CNF.SparseParityCounter
import Mathlib.Data.List.GetD

/-!
# Definitions and semantic exactness for the native sparse `k`-CNF leaf counter

This module defines the executable Section 6.3 (eq. (6.4), p. 43) sparse `k`-CNF model-counting
procedures from [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]—guards,
compiled-system invariants, fast path, declared-range counter, and normalized leaf counter—and
proves their structural invariants, output caps, and exactness against `CNF.modelCountOn`.

## Main definitions

* `Cslib.Complexity.SparseCNFLeafCounter.hasEmptyClause`,
  `Cslib.Complexity.SparseCNFLeafCounter.entersSparseFastPath`: Boolean input guards.
* `Cslib.Complexity.SparseCNFLeafCounter.IsCompiledSparseSystem`: canonicality, sparsity, degree,
  and variable-range invariant for compiled `𝔽₂` systems.
* `Cslib.Complexity.SparseCNFLeafCounter.compiledRowCounter`,
  `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFFastPath`,
  `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFDeclaredCounter`,
  `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFLeafCounter`: Section 6.3 counters.

## Main results

* `Cslib.Complexity.SparseCNFLeafCounter.hasEmptyClause_eq_true_iff`,
  `Cslib.Complexity.SparseCNFLeafCounter.entersSparseFastPath_eq_true_iff`: guard specs.
* `Cslib.Complexity.SparseCNFLeafCounter.greedyRowListLength_le_initialRowWeightBound`:
  greedy candidate row weight is bounded by `initialRowWeightBound`.
* `Cslib.Complexity.SparseCNFLeafCounter.isCompiledSparseSystem_compileParitySystemBounded`,
  `Cslib.Complexity.SparseCNFLeafCounter.commonZeroCount_compileParitySystemBounded_eq_numPassing`:
  structural invariant and semantic bridge to `equationToFinset` and `CNF.parityRowSystem`.
* `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFDeclaredCounter_le_two_pow`,
  `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFDeclaredCounter_eq_modelCountOn`,
  `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFDeclaredCounter_exhaustive_eq_modelCountOn`:
  output cap and exactness of `sparseCNFDeclaredCounter`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.3, eq. (6.4), p. 43.
-/

public section

namespace Cslib.Complexity.SparseCNFLeafCounter

open Finset Cslib.BitString Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.GreedyContext
open Cslib.Complexity.InitialTestsSearch

/-! ### 1. Guards, Compiled-System Invariant, and Core Definitions -/

/-- Boolean check for whether `ψ` contains an empty clause `[]`. -/
@[expose] def hasEmptyClause (ψ : CNF ℕ) : Bool := ψ.any List.isEmpty

/-- Guard characterizing inputs `(N, B, ψ)` entering the Section 6.3 parity-test fast path. -/
@[expose] def entersSparseFastPath (k N₀ N B : ℕ) (ψ : CNF ℕ) : Bool :=
  validDeclaredInput k N ψ && !ψ.isEmpty && !hasEmptyClause ψ &&
    !decide (N < N₀) && decide (ψ.length ≤ B * N)

/-- Sparsity, canonicality, degree, and variable-range invariant for compiled `𝔽₂` systems. -/
@[expose] def IsCompiledSparseSystem (k N maxEqs maxTerms : ℕ) (sys : List (List (List ℕ))) :
    Prop :=
  sys.length ≤ maxEqs ∧ ∀ eq ∈ sys, IsCanonicalEquation eq ∧ eq.length ≤ maxTerms ∧
    ∀ mon ∈ eq, mon.length ≤ k ∧ ∀ v ∈ mon, v < N

/-- Evaluates `polyCounter (N, compileParitySystemBounded k ψ rows)` when `rows.length ≤ 6 * N`. -/
@[expose] def compiledRowCounter (k : ℕ) (polyCounter : ℕ × List (List (List ℕ)) → ℕ)
    (q : (ℕ × CNF ℕ) × List (List Bool)) : ℕ :=
  let ((N, ψ), rows) := q
  if decide (rows.length ≤ 6 * N) then
    polyCounter (N, compileParitySystemBounded k ψ rows)
  else 0

/-- Deterministic Section 6.3 fast path: initial Tanner rows via `initialTestsRows`, `3 * N` rounds
of `greedyParityRows`, and one final `compiledRowCounter` call capped at `2 ^ N`. -/
@[expose] def sparseCNFFastPath (k N B : ℕ) (polyCounter : ℕ × List (List (List ℕ)) → ℕ)
    (ψ : CNF ℕ) : ℕ :=
  let m := ψ.length
  let finalRows := greedyParityRows (fun rows => compiledRowCounter k polyCounter ((N, ψ), rows))
    N m (greedyRowListLength B m) (initialTestsRows m B)
  min (2 ^ N) (compiledRowCounter k polyCounter ((N, ψ), finalRows))

/-- **Section 6.3 declared-range sparse `k`-CNF model counter.**
Returns `0` if invalid, `2 ^ N` on `[]`, `0` if `[] ∈ ψ`, `countCNFExhaustive (N, ψ)` if `N < N₀`,
`sparseCNFFastPath k N B polyCounter ψ` if `ψ.length ≤ B * N`, and `0` otherwise. -/
@[expose] def sparseCNFDeclaredCounter {P : Type*} (NOf BOf : P → ℕ) (k N₀ : ℕ)
    (polyCounter : ℕ × List (List (List ℕ)) → ℕ) (x : P × CNF ℕ) : ℕ :=
  let N := NOf x.1; let B := BOf x.1; let ψ := x.2
  if validDeclaredInput k N ψ then
    if ψ.isEmpty then 2 ^ N
    else if hasEmptyClause ψ then 0
    else if decide (N < N₀) then countCNFExhaustive (N, ψ)
    else if decide (ψ.length ≤ B * N) then sparseCNFFastPath k N B polyCounter ψ
    else 0
  else 0

/-- Normalized Section 6.3 sparse `k`-CNF leaf provider.
Returns `ψ.modelCount` on valid sparse or below-threshold inputs, as well as empty formulas and
formulas containing an empty clause. The supplied `polyCounter` must be exact on the compiled sparse
systems required by `sparseCNFLeafCounter_eq_modelCount`. -/
@[expose] def sparseCNFLeafCounter {P : Type*} (NOf BOf : P → ℕ) (k N₀ : ℕ)
    (polyCounter : ℕ × List (List (List ℕ)) → ℕ) (x : P × CNF ℕ) : ℕ :=
  normalizeDeclaredLeaf NOf (sparseCNFDeclaredCounter NOf BOf k N₀ polyCounter) x

/-! ### 2. Structural & Semantic Proofs for Guards, Compilation, and Greedy Search -/

/-- `hasEmptyClause ψ = true` iff the empty clause `[]` belongs to `ψ`. -/
theorem hasEmptyClause_eq_true_iff {ψ : CNF ℕ} : hasEmptyClause ψ = true ↔ [] ∈ ψ := by
  simp only [hasEmptyClause, List.any_eq_true, List.isEmpty_iff]
  exact ⟨fun ⟨_, hc, hnil⟩ => hnil ▸ hc, fun h => ⟨[], h, rfl⟩⟩

/-- Characterizes inputs entering the Section 6.3 sparse fast path. -/
theorem entersSparseFastPath_eq_true_iff {k N₀ N B : ℕ} {ψ : CNF ℕ} :
    entersSparseFastPath k N₀ N B ψ = true ↔
      validDeclaredInput k N ψ = true ∧ ψ.isEmpty = false ∧ hasEmptyClause ψ = false ∧
        N₀ ≤ N ∧ ψ.length ≤ B * N := by
  simp only [entersSparseFastPath, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, and_assoc]

/-- A valid non-empty formula without an empty clause has at least one variable and one clause. -/
theorem one_le_of_validDeclaredInput {k N : ℕ} {ψ : CNF ℕ}
    (hvalid : validDeclaredInput k N ψ = true) (hne : ψ.isEmpty = false)
    (hnil : hasEmptyClause ψ = false) : 1 ≤ N ∧ 1 ≤ ψ.length := by
  obtain ⟨_, hsub⟩ := validDeclaredInput_eq_true_iff.mp hvalid
  rcases ψ with _ | ⟨_ | ⟨l, ls⟩, cs⟩
  · simp at hne
  · exact False.elim (Bool.false_ne_true (hnil ▸ hasEmptyClause_eq_true_iff.mpr List.mem_cons_self))
  · have hlt := Finset.mem_range.mp (hsub (List.mem_toFinset.mpr
      (CNF.mem_vars.mpr ⟨l :: ls, List.mem_cons_self, l.2, List.mem_cons_self⟩)))
    exact ⟨by omega, by simp⟩

/-- The greedy candidate row weight `greedyRowListLength B m` is bounded by
`initialRowWeightBound B m`. -/
theorem greedyRowListLength_le_initialRowWeightBound (B m : ℕ) :
    greedyRowListLength B m ≤ initialRowWeightBound B m :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

private theorem greedyRowListLength_pos {B m : ℕ} (hB : 1 ≤ B) : 1 ≤ greedyRowListLength B m :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow 2 B hB))
    (Nat.one_le_pow 2 (Nat.log 2 m + 1) (Nat.succ_pos _))

/-- Every `compileParitySystemBounded k ψ rows` on a width-`≤ k` formula with variables `< N`,
`rows.length ≤ maxEqs`, and row Hamming weights `≤ W` satisfies `IsCompiledSparseSystem`. -/
theorem isCompiledSparseSystem_compileParitySystemBounded {k N maxEqs W : ℕ} {ψ : CNF ℕ}
    (hw : ∀ c ∈ ψ, c.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range N)
    {rows : List (List Bool)} (hlen : rows.length ≤ maxEqs) (hwt : ∀ r ∈ rows, r.count true ≤ W) :
    IsCompiledSparseSystem k N maxEqs (W * 2 ^ k) (compileParitySystemBounded k ψ rows) := by
  rw [compileParitySystemBounded_eq_compileParitySystem hw]
  refine ⟨by simpa only [compileParitySystem, List.length_map] using hlen, fun eq heq => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp heq
  refine ⟨isCanonicalEquation_compileParityRow ψ r,
    (length_compileParityRow_le hw r).trans (Nat.mul_le_mul_right _ (hwt r hr)),
    fun mon hmon => ⟨length_mem_compileParityRow_le hw r hmon, fun v hv => ?_⟩⟩
  exact Finset.mem_range.mp
    (hsub (List.mem_toFinset.mpr (mem_vars_of_mem_compileParityRow hmon hv)))

private def toFinCNF (N : ℕ) (hN : 1 ≤ N) (ψ : CNF ℕ) : CNF (Fin N) :=
  ψ.relabel fun v => ⟨v % N, Nat.mod_lt v hN⟩

private def extendFinAssign {N : ℕ} (σ : Fin N → Bool) (v : ℕ) : Bool :=
  (List.ofFn σ).getD v false

private theorem extendFinAssign_lt {N : ℕ} (σ : Fin N → Bool) {v : ℕ} (hlt : v < N) :
    extendFinAssign σ v = σ ⟨v, hlt⟩ := by
  rw [extendFinAssign, List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]

private theorem eval_toFinCNF_eq {N : ℕ} (hN : 1 ≤ N) {ψ : CNF ℕ}
    (hsub : ψ.vars.toFinset ⊆ Finset.range N) (σ : Fin N → Bool) :
    (toFinCNF N hN ψ).eval σ = ψ.eval (extendFinAssign σ) := by
  rw [toFinCNF, CNF.eval_relabel]; refine CNF.eval_congr fun v hv => ?_
  have hlt := Finset.mem_range.mp (hsub (List.mem_toFinset.mpr hv))
  simp only [Function.comp_apply, Nat.mod_eq_of_lt hlt, extendFinAssign_lt σ hlt]

private theorem get_eval_toFinCNF_eq {N : ℕ} (hN : 1 ≤ N) {ψ : CNF ℕ}
    (hsub : ψ.vars.toFinset ⊆ Finset.range N) (σ : Fin N → Bool)
    (e : Fin (toFinCNF N hN ψ).length) :
    ((toFinCNF N hN ψ).get e).eval σ =
      (ψ.get ⟨e.val, by simpa only [toFinCNF, CNF.relabel, List.length_map] using e.isLt⟩).eval
        (extendFinAssign σ) := by
  have he_lt : e.val < ψ.length := by
    simpa only [toFinCNF, CNF.relabel, List.length_map] using e.isLt
  change ((ψ.map (Clause.relabel fun v => ⟨v % N, Nat.mod_lt v hN⟩))[e.val]).eval σ =
    ψ[e.val].eval (extendFinAssign σ)
  rw [List.getElem_map, Clause.eval_relabel]; apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  refine exists_congr fun b => and_congr_right fun hb1 => ?_
  have hlt := Finset.mem_range.mp (hsub (List.mem_toFinset.mpr
    (CNF.mem_vars.mpr ⟨ψ[e.val], List.getElem_mem he_lt, b.2, hb1⟩)))
  simp only [Function.comp_apply, Nat.mod_eq_of_lt hlt, extendFinAssign_lt σ hlt]

private theorem passesTests_toFinCNF_iff {N : ℕ} (hN : 1 ≤ N) {ψ : CNF ℕ}
    (hsub : ψ.vars.toFinset ⊆ Finset.range N) (rows : List (List Bool)) (σ : Fin N → Bool) :
    PassesTests (toFinCNF N hN ψ).violations
        (rows.map (ofList (toFinCNF N hN ψ).length)) σ ↔
      PassesTests ψ.violations (rows.map fun r (e : Fin ψ.length) => r.getD e.val false)
        (extendFinAssign σ) := by
  have hlen : (toFinCNF N hN ψ).length = ψ.length := by
    simp only [toFinCNF, CNF.relabel, List.length_map]
  simp only [PassesTests, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun r _ => ?_
  rw [show ofList (toFinCNF N hN ψ).length r ⬝ᵥ (toFinCNF N hN ψ).violations σ =
      (fun e : Fin ψ.length => r.getD e.val false) ⬝ᵥ ψ.violations (extendFinAssign σ) from
    Fintype.sum_equiv (finCongr hlen) _ _ fun i => by
      simp only [finCongr_apply, Fin.val_cast, ofList, CNF.violations,
        get_eval_toFinCNF_eq hN hsub]; rfl]

private theorem card_sat_toFinCNF_eq_modelCountOn {N : ℕ} (hN : 1 ≤ N) {ψ : CNF ℕ}
    (hsub : ψ.vars.toFinset ⊆ Finset.range N) :
    #{σ : Fin N → Bool | (toFinCNF N hN ψ).eval σ = true} = ψ.modelCountOn (Finset.range N) := by
  let eqv : (Fin N → Bool) ≃ (↥(Finset.range N) → Bool) :=
    ⟨fun σ v => σ ⟨v.val, Finset.mem_range.mp v.property⟩,
      fun τ i => τ ⟨i.val, Finset.mem_range.mpr i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  have heval (σ : Fin N → Bool) : (toFinCNF N hN ψ).eval σ =
      ψ.eval (fun v => if hv : v ∈ Finset.range N then eqv σ ⟨v, hv⟩ else false) := by
    rw [eval_toFinCNF_eq hN hsub σ]; refine CNF.eval_congr fun v hv => ?_
    have hlt := Finset.mem_range.mp (hsub (List.mem_toFinset.mpr hv))
    simp only [Finset.mem_range.mpr hlt, ↓reduceDIte, extendFinAssign_lt σ hlt]; rfl
  rw [CNF.modelCountOn]
  exact Finset.card_bij (fun σ _ => eqv σ)
    (fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval] at hσ ⊢; exact hσ)
    (fun _ _ _ _ h => eqv.injective h)
    (fun τ hτ => ⟨eqv.symm τ, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval, eqv.apply_symm_apply] at hτ ⊢
      exact hτ, eqv.apply_symm_apply τ⟩)

/-- **Semantic bridge to `equationToFinset` and `CNF.parityRowSystem`**: on a width-`≤ k` formula
`ψ` with variables `< N` (`1 ≤ N`), `commonZeroCount` on `compileParitySystemBounded k ψ rows`
equals both `numPassing` and `commonZeroCount` on `(relabel ... ψ).parityRowSystem`. -/
theorem commonZeroCount_compileParitySystemBounded_eq_numPassing {k N : ℕ} (hN : 1 ≤ N)
    {ψ : CNF ℕ} (hw : ∀ c ∈ ψ, c.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range N)
    (rows : List (List Bool)) :
    let sys := compileParitySystemBounded k ψ rows
    let ψFin : CNF (Fin N) := ψ.relabel fun v => ⟨v % N, Nat.mod_lt v hN⟩
    commonZeroCount (Finset.univ : Finset (Fin sys.length))
        (fun i : Fin sys.length => equationToFinset N sys[i]) =
      numPassing ψFin.violations (rows.map (ofList ψFin.length)) ∧
    commonZeroCount (Finset.univ : Finset (Fin sys.length))
        (fun i : Fin sys.length => equationToFinset N sys[i]) =
      commonZeroCount Finset.univ (ψFin.parityRowSystem (rows.map (ofList ψFin.length))) := by
  dsimp only; set sys := compileParitySystemBounded k ψ rows
  have hsys_eq : sys = compileParitySystem ψ rows :=
    compileParitySystemBounded_eq_compileParitySystem hw rows
  have hcanon : ∀ eq ∈ sys, IsCanonicalEquation eq ∧ ∀ m ∈ eq, ∀ v ∈ m, v < N := by
    rw [hsys_eq]; intro eq heq; obtain ⟨r, _, rfl⟩ := List.mem_map.mp heq
    exact ⟨isCanonicalEquation_compileParityRow ψ r, fun m hm v hv =>
      Finset.mem_range.mp (hsub (List.mem_toFinset.mpr (mem_vars_of_mem_compileParityRow hm hv)))⟩
  have hnum : commonZeroCount (Finset.univ : Finset (Fin sys.length))
        (fun i : Fin sys.length => equationToFinset N sys[i]) =
      numPassing (toFinCNF N hN ψ).violations (rows.map (ofList (toFinCNF N hN ψ).length)) := by
    rw [← countSystemExhaustive_eq_commonZeroCount hcanon, countSystemExhaustive_eq_card_filter,
      hsys_eq, numPassing]
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      evalSystem_compileParitySystem_iff_passesTests, passesTests_toFinCNF_iff hN hsub]; rfl
  exact ⟨hnum, hnum.trans (CNF.commonZeroCount_parityRowSystem (toFinCNF N hN ψ) _).symm⟩

/-- Unconditional upper bound: `sparseCNFDeclaredCounter` never exceeds `2 ^ NOf x.1`. -/
theorem sparseCNFDeclaredCounter_le_two_pow {P : Type*} (NOf BOf : P → ℕ) (k N₀ : ℕ)
    (polyCounter : ℕ × List (List (List ℕ)) → ℕ) (x : P × CNF ℕ) :
    sparseCNFDeclaredCounter NOf BOf k N₀ polyCounter x ≤ 2 ^ NOf x.1 := by
  unfold sparseCNFDeclaredCounter sparseCNFFastPath; dsimp only
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _
  · rw [countCNFExhaustive_eq_modelCountOn_range (NOf x.1) x.2]
    simpa only [Finset.card_range] using
      CNF.modelCountOn_le_two_pow_card x.2 (Finset.range (NOf x.1))
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **Exactness of `sparseCNFDeclaredCounter` (§6.3, Lemmas 6.1–6.2).** -/
theorem sparseCNFDeclaredCounter_eq_modelCountOn {P : Type*} {NOf BOf : P → ℕ} {k N₀ : ℕ}
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ} {p : P} {ψ : CNF ℕ}
    (hw : ∀ c ∈ ψ, c.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range (NOf p))
    (hdom : ψ.length ≤ BOf p * NOf p ∨ ψ = [] ∨ [] ∈ ψ ∨ NOf p < N₀)
    (hpoly : N₀ ≤ NOf p → ∀ sys : List (List (List ℕ)),
      IsCompiledSparseSystem k (NOf p) (6 * NOf p)
        (initialRowWeightBound (BOf p) ψ.length * 2 ^ k) sys →
      polyCounter (NOf p, sys) =
        commonZeroCount (Finset.univ : Finset (Fin sys.length))
          (fun i : Fin sys.length => equationToFinset (NOf p) sys[i])) :
    sparseCNFDeclaredCounter NOf BOf k N₀ polyCounter (p, ψ) =
      ψ.modelCountOn (Finset.range (NOf p)) := by
  have hvalid : validDeclaredInput k (NOf p) ψ = true :=
    validDeclaredInput_eq_true_iff.mpr ⟨hw, hsub⟩
  unfold sparseCNFDeclaredCounter; simp only [hvalid, ↓reduceIte]
  by_cases he : ψ.isEmpty = true
  · simp only [he, ↓reduceIte]; rw [List.isEmpty_iff.mp he, CNF.modelCountOn_nil, Finset.card_range]
  · simp only [Bool.not_eq_true] at he; simp only [he, Bool.false_eq_true, ↓reduceIte]
    by_cases hnil : hasEmptyClause ψ = true
    · simp only [hnil, ↓reduceIte]
      exact (CNF.modelCountOn_eq_zero_of_nil_mem (hasEmptyClause_eq_true_iff.mp hnil) _).symm
    · simp only [Bool.not_eq_true] at hnil; simp only [hnil, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : NOf p < N₀
      · simp only [decide_eq_true hlt, ↓reduceIte]
        exact countCNFExhaustive_eq_modelCountOn_range (NOf p) ψ
      · have hge := Nat.le_of_not_lt hlt
        simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        have hmB : ψ.length ≤ BOf p * NOf p := by
          rcases hdom with hm | rfl | hmem | hlt'
          · exact hm
          · simp at he
          · exact False.elim (Bool.false_ne_true (hnil ▸ hasEmptyClause_eq_true_iff.mpr hmem))
          · exact False.elim (hlt hlt')
        simp only [decide_eq_true hmB, ↓reduceIte]
        obtain ⟨hN1, _⟩ := one_le_of_validDeclaredInput hvalid he hnil
        have hB1 : 1 ≤ BOf p := by grind
        obtain ⟨_, hinit_rows, hinit_dist⟩ := initialTestsRows_spec hN1 hB1 hmB
        let ψFin := toFinCNF (NOf p) hN1 ψ
        have hcard : Fintype.card (Fin (NOf p)) = NOf p := Fintype.card_fin (NOf p)
        have hlen_fin : ψFin.length = ψ.length := by
          simp only [ψFin, toFinCNF, CNF.relabel, List.length_map]
        have hgreedy := count_greedy_eq_card_sat (compiledRowCounter k polyCounter)
          (NOf p, ψ) ψFin (P := greedyRowListLength (BOf p) ψ.length)
          (by rw [hcard]; exact hN1) (greedyRowListLength_pos hB1)
          (initRows := initialTestsRows ψ.length (BOf p))
          (fun r hr => (hinit_rows r hr).1.trans hlen_fin.symm)
          (fun rows _ hrows_len hrows_wt => by
            have h6 : rows.length ≤ 6 * NOf p := by rw [hcard] at hrows_len; omega
            have hwt : ∀ r ∈ rows, r.count true ≤ initialRowWeightBound (BOf p) ψ.length :=
              fun r hr => (hrows_wt r hr).elim (fun h => (hinit_rows r h).2) fun hP =>
                hP.trans (greedyRowListLength_le_initialRowWeightBound _ _)
            have his := isCompiledSparseSystem_compileParitySystemBounded hw hsub h6 hwt
            simp only [compiledRowCounter, decide_eq_true h6, ↓reduceIte]; rw [hpoly hge _ his]
            exact (commonZeroCount_compileParitySystemBounded_eq_numPassing hN1 hw hsub rows).1)
          (fun σ hpass hfalse => by
            have hz_ne : ψFin.violations σ ≠ 0 := fun h0 =>
              Bool.false_ne_true (hfalse.symm.trans ((CNF.violations_eq_zero_iff ψFin σ).mp h0))
            have hdot : ∀ row ∈ initialTestsRows ψ.length (BOf p),
                ofList ψ.length row ⬝ᵥ
                  (fun e : Fin ψ.length => ψFin.violations σ ⟨e.val, by omega⟩) = false :=
              fun row hrow => (Fintype.sum_equiv (finCongr hlen_fin) _ _ fun _ => rfl).symm.trans
                (hpass (ofList ψFin.length row) (List.mem_map_of_mem hrow))
            let eqv : Fin ψ.length ≃ Fin ψFin.length := finCongr hlen_fin.symm
            have hwt_eq : weight (fun e : Fin ψ.length => ψFin.violations σ ⟨e.val, by omega⟩) =
                weight (ψFin.violations σ) :=
              Finset.card_bij (fun i _ => eqv i)
                (fun _ hi => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
                (fun _ _ _ _ h => eqv.injective h)
                (fun j hj => ⟨eqv.symm j,
                  by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj,
                  eqv.apply_symm_apply j⟩)
            have hz_ne' : (fun e : Fin ψ.length => ψFin.violations σ ⟨e.val, by omega⟩) ≠ 0 :=
              fun h0 => hz_ne (funext fun e => congrFun h0 ⟨e.val, by omega⟩)
            have hdist := hinit_dist _ hz_ne' hdot
            rw [hwt_eq] at hdist; exact hlen_fin.le.trans hdist)
        rw [hcard, hlen_fin, card_sat_toFinCNF_eq_modelCountOn hN1 hsub] at hgreedy
        unfold sparseCNFFastPath; dsimp only; rw [hgreedy]
        exact Nat.min_eq_right (by
          simpa only [Finset.card_range] using
            CNF.modelCountOn_le_two_pow_card ψ (Finset.range (NOf p)))

/-- Instantiation of `sparseCNFDeclaredCounter` with `countSystemExhaustive` computes
`ψ.modelCountOn (Finset.range (NOf p))` unconditionally on every valid sparse formula. -/
theorem sparseCNFDeclaredCounter_exhaustive_eq_modelCountOn {P : Type*} {NOf BOf : P → ℕ}
    {k N₀ : ℕ} {p : P} {ψ : CNF ℕ}
    (hw : ∀ c ∈ ψ, c.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range (NOf p))
    (hdom : ψ.length ≤ BOf p * NOf p ∨ ψ = [] ∨ [] ∈ ψ ∨ NOf p < N₀) :
    sparseCNFDeclaredCounter NOf BOf k N₀ countSystemExhaustive (p, ψ) =
      ψ.modelCountOn (Finset.range (NOf p)) :=
  sparseCNFDeclaredCounter_eq_modelCountOn hw hsub hdom fun _ _ hsys =>
    countSystemExhaustive_eq_commonZeroCount fun eq heq =>
      ⟨(hsys.2 eq heq).1, fun m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv⟩

end Cslib.Complexity.SparseCNFLeafCounter
