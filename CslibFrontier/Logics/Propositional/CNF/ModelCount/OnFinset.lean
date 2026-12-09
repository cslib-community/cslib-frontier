/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Relabel
import Mathlib.Data.Fintype.BigOperators

/-!
# Declared-variable CNF model counting and normalization

`Cslib.Logic.PL.CNF.countModelsOn φ declared` counts the Boolean assignments on a finite declared
variable set `declared : Finset V` whose extension by `false` outside `declared` satisfies `φ`.
When `declared` contains every variable occurring in `φ`, each unused declared variable contributes
an independent factor of `2`, so `φ.countModelsOn declared = 2 ^ (declared.card - φ.numVars) *
φ.modelCount` (`countModelsOn_eq_mul_modelCount`), specializing to `φ.modelCount` on
`φ.vars.toFinset` (`countModelsOn_vars`).

The module also provides:

* **Dense index relabeling** along `φ.distinctVars.idxOf`, transporting `φ` to a formula over
  `Finset.range φ.numVars` while preserving `modelCount` and `countModelsOn`
  (`vars_relabel_idxOf_distinctVars`, `modelCount_relabel_idxOf_distinctVars`,
  `countModelsOn_relabel_idxOf_distinctVars`).
* **Declared-input validation** (`isValidDeclaredCNF`), a computable predicate checking clause
  width `≤ k` and variable indices `< N` (`isValidDeclaredCNF_eq_true_iff`).
* **Declared-count rescaling** (`rescaleDeclaredCount`), right-shifting a declared-universe count
  by `NOf x.1 - x.2.distinctVars.length` bits to recover `modelCount` and preserve the
  `2 ^ numVars` bound (`rescaleDeclaredCount_eq_div`, `rescaleDeclaredCount_eq_modelCount`,
  `rescaleDeclaredCount_le_two_pow_numVars`).

## Main definitions

* `Cslib.Logic.PL.CNF.countModelsOn`: number of satisfying Boolean assignments on a declared
  `Finset V`.
* `Cslib.Logic.PL.CNF.isValidDeclaredCNF`: computable check that every clause has width at most
  `k` and every variable is strictly below `N`.
* `Cslib.Logic.PL.CNF.rescaleDeclaredCount`: bit-shift normalization from a declared count on
  `NOf x.1` variables back to occurring variables.

## Main results

* `Cslib.Logic.PL.CNF.countModelsOn_vars`, `Cslib.Logic.PL.CNF.countModelsOn_nil`,
  `Cslib.Logic.PL.CNF.countModelsOn_eq_zero_of_nil_mem`,
  `Cslib.Logic.PL.CNF.countModelsOn_eq_mul_modelCount`: basic identities and scaling by unused
  declared variables.
* `Cslib.Logic.PL.CNF.vars_relabel_idxOf_distinctVars`,
  `Cslib.Logic.PL.CNF.modelCount_relabel_idxOf_distinctVars`,
  `Cslib.Logic.PL.CNF.countModelsOn_relabel_idxOf_distinctVars`: dense relabeling to
  `Finset.range φ.numVars`.
* `Cslib.Logic.PL.CNF.isValidDeclaredCNF_eq_true_iff`: semantic characterization of
  `isValidDeclaredCNF`.
* `Cslib.Logic.PL.CNF.rescaleDeclaredCount_eq_div`,
  `Cslib.Logic.PL.CNF.rescaleDeclaredCount_eq_modelCount`,
  `Cslib.Logic.PL.CNF.rescaleDeclaredCount_le_two_pow_numVars`: division identity, exact
  `modelCount` recovery, and `2 ^ numVars` upper bound.
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF

section DeclaredCount

variable {V : Type*} [DecidableEq V]

/-- Number of Boolean assignments on the declared finite variable set `declared` whose extension
by `false` outside `declared` satisfies `φ`. -/
def countModelsOn (φ : CNF V) (declared : Finset V) : ℕ :=
  (Finset.univ.filter fun σ : declared → Bool =>
    φ.eval (fun v => if h : v ∈ declared then σ ⟨v, h⟩ else false) = true).card

/-- Counting satisfying assignments on the occurring variables `φ.vars.toFinset` agrees with
`CNF.modelCount`. -/
@[simp]
theorem countModelsOn_vars (φ : CNF V) :
    φ.countModelsOn φ.vars.toFinset = φ.modelCount :=
  rfl

/-- The empty CNF formula is satisfied by all `2 ^ declared.card` assignments on `declared`. -/
@[simp]
theorem countModelsOn_nil (declared : Finset V) :
    countModelsOn ([] : CNF V) declared = 2 ^ declared.card := by
  simp [countModelsOn]

/-- Any CNF formula containing the empty clause has zero satisfying assignments on every
declared variable set. -/
theorem countModelsOn_eq_zero_of_nil_mem {φ : CNF V} (h : [] ∈ φ) (declared : Finset V) :
    φ.countModelsOn declared = 0 := by
  rw [countModelsOn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hsat
  simpa using (CNF.eval_eq_true_iff _ φ).mp hsat [] h

/-- Whenever every variable occurring in `φ` belongs to `declared`, each of the
`declared.card - φ.numVars` unused declared variables multiplies `φ.modelCount` by `2`. -/
theorem countModelsOn_eq_mul_modelCount (φ : CNF V) (declared : Finset V)
    (hvars : φ.vars.toFinset ⊆ declared) :
    φ.countModelsOn declared = 2 ^ (declared.card - φ.numVars) * φ.modelCount := by
  let ext (σ : declared → Bool) (v : V) : Bool :=
    if h : v ∈ declared then σ ⟨v, h⟩ else false
  let split :
      {σ : declared → Bool // φ.eval (ext σ) = true} ≃
        ((↥(declared \ φ.vars.toFinset) → Bool) ×
          {τ : φ.vars.toFinset → Bool // φ.eval (φ.extendAssignment τ) = true}) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        (fun v => σ ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩,
          ⟨fun v => σ ⟨v.val, hvars v.property⟩, by
            refine (CNF.eval_congr fun v hv => ?_).trans hσ
            have hvm : v ∈ φ.vars.toFinset := List.mem_toFinset.mpr hv
            simp only [CNF.extendAssignment, ext, hvm, hvars hvm, ↓reduceDIte]⟩)
      invFun := fun ⟨ρ, ⟨τ, hτ⟩⟩ =>
        ⟨fun v =>
          if hv : v.val ∈ φ.vars.toFinset then τ ⟨v.val, hv⟩
          else ρ ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩, by
          refine (CNF.eval_congr fun v hv => ?_).trans hτ
          have hvm : v ∈ φ.vars.toFinset := List.mem_toFinset.mpr hv
          simp only [CNF.extendAssignment, ext, hvm, hvars hvm, ↓reduceDIte]⟩
      left_inv := fun ⟨σ, _⟩ => by
        apply Subtype.ext
        funext ⟨v, hv⟩
        by_cases hvm : v ∈ φ.vars.toFinset <;> simp [hvm]
      right_inv := fun ⟨ρ, ⟨τ, _⟩⟩ => by
        refine Prod.ext (funext fun ⟨v, hv⟩ => ?_) (Subtype.ext (funext fun ⟨v, hv⟩ => ?_))
        · simp [(Finset.mem_sdiff.mp hv).2]
        · simp [hv] }
  have hcard := Fintype.card_congr split
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Fintype.card_subtype, Finset.card_sdiff_of_subset hvars] at hcard
  exact hcard

/-! ### Dense index relabeling -/

/-- Relabeling `φ` by each variable's index in `φ.distinctVars` maps its occurring variable set
onto `Finset.range φ.numVars`. -/
theorem vars_relabel_idxOf_distinctVars (φ : CNF V) :
    (φ.relabel φ.distinctVars.idxOf).vars.toFinset = Finset.range φ.numVars := by
  ext i
  simp only [List.mem_toFinset, CNF.vars_relabel, List.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← CNF.length_distinctVars]
    exact List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hv)
  · intro hi
    have hi' : i < φ.distinctVars.length := by rwa [CNF.length_distinctVars]
    refine ⟨φ.distinctVars[i]'hi', CNF.mem_distinctVars.mp (List.getElem_mem hi'), ?_⟩
    exact (CNF.nodup_distinctVars φ).idxOf_getElem i hi'

/-- Relabeling `φ` by `φ.distinctVars.idxOf` preserves `CNF.modelCount`. -/
theorem modelCount_relabel_idxOf_distinctVars (φ : CNF V) :
    (φ.relabel φ.distinctVars.idxOf).modelCount = φ.modelCount := by
  refine modelCount_relabel_of_injOn φ fun u hu v hv heq => ?_
  have hu' : φ.distinctVars.idxOf u < φ.distinctVars.length :=
    List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hu)
  have hv' : φ.distinctVars.idxOf v < φ.distinctVars.length :=
    List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hv)
  rw [← List.getElem_idxOf hu', ← List.getElem_idxOf hv']
  simp only [heq]

/-- After dense relabeling along `φ.distinctVars.idxOf`, the declared model count on
`Finset.range φ.numVars` equals `φ.modelCount`. -/
theorem countModelsOn_relabel_idxOf_distinctVars (φ : CNF V) :
    (φ.relabel φ.distinctVars.idxOf).countModelsOn (Finset.range φ.numVars) = φ.modelCount := by
  rw [← vars_relabel_idxOf_distinctVars, countModelsOn_vars,
    modelCount_relabel_idxOf_distinctVars]

end DeclaredCount

/-! ### Declared-input validity guard -/

/-- Computable Boolean guard checking that every clause of `φ` has length at most `k` and every
occurring variable of `φ` is strictly less than `N`. -/
def isValidDeclaredCNF (k N : ℕ) (φ : CNF ℕ) : Bool :=
  φ.all (fun c => decide (c.length ≤ k)) && φ.vars.all (fun v => decide (v < N))

/-- `isValidDeclaredCNF k N φ = true` holds iff every clause of `φ` has width at most `k` and all
occurring variables of `φ` belong to `Finset.range N`. -/
theorem isValidDeclaredCNF_eq_true_iff {k N : ℕ} {φ : CNF ℕ} :
    isValidDeclaredCNF k N φ = true ↔
      (∀ c ∈ φ, c.length ≤ k) ∧ φ.vars.toFinset ⊆ Finset.range N := by
  simp [isValidDeclaredCNF, Finset.subset_iff]

/-! ### Declared-count right-shift normalization -/

/-- Rescale a declared-universe model count `h x` over `NOf x.1` declared variables down to the
occurring variables of `x.2` by right-shifting by `NOf x.1 - x.2.distinctVars.length` bits. -/
def rescaleDeclaredCount {P : Type*} (NOf : P → ℕ) (h : P × CNF ℕ → ℕ) (x : P × CNF ℕ) : ℕ :=
  h x >>> (NOf x.1 - x.2.distinctVars.length)

/-- Bit right-shift rescaling equals integer division by `2 ^ (NOf x.1 - x.2.numVars)`. -/
theorem rescaleDeclaredCount_eq_div {P : Type*} (NOf : P → ℕ) (h : P × CNF ℕ → ℕ)
    (x : P × CNF ℕ) :
    rescaleDeclaredCount NOf h x = h x / 2 ^ (NOf x.1 - x.2.numVars) := by
  rw [rescaleDeclaredCount, Nat.shiftRight_eq_div_pow, CNF.length_distinctVars]

/-- When all occurring variables of `ψ` lie in `Finset.range (NOf p)` and `h (p, ψ)` computes
`ψ.countModelsOn (Finset.range (NOf p))`, rescaling recovers `ψ.modelCount`. -/
theorem rescaleDeclaredCount_eq_modelCount {P : Type*} {NOf : P → ℕ} {h : P × CNF ℕ → ℕ}
    {p : P} {ψ : CNF ℕ} (hsub : ψ.vars.toFinset ⊆ Finset.range (NOf p))
    (hh : h (p, ψ) = ψ.countModelsOn (Finset.range (NOf p))) :
    rescaleDeclaredCount NOf h (p, ψ) = ψ.modelCount := by
  rw [rescaleDeclaredCount_eq_div, hh, countModelsOn_eq_mul_modelCount ψ _ hsub,
    Finset.card_range, Nat.mul_div_right _ (Nat.two_pow_pos _)]

/-- When all occurring variables of `ψ` lie in `Finset.range (NOf p)` and `h (p, ψ) ≤ 2 ^ NOf p`,
the rescaled count does not exceed `2 ^ ψ.numVars`. -/
theorem rescaleDeclaredCount_le_two_pow_numVars {P : Type*} {NOf : P → ℕ} {h : P × CNF ℕ → ℕ}
    {p : P} {ψ : CNF ℕ} (hsub : ψ.vars.toFinset ⊆ Finset.range (NOf p))
    (hh : h (p, ψ) ≤ 2 ^ NOf p) :
    rescaleDeclaredCount NOf h (p, ψ) ≤ 2 ^ ψ.numVars := by
  have hle : ψ.numVars ≤ NOf p := by
    simpa only [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
  have hpow : 2 ^ NOf p = 2 ^ (NOf p - ψ.numVars) * 2 ^ ψ.numVars := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [rescaleDeclaredCount_eq_div]
  refine (Nat.div_le_div_right hh).trans_eq ?_
  dsimp only
  rw [hpow, Nat.mul_div_right _ (Nat.two_pow_pos _)]

end Cslib.Logic.PL.CNF
