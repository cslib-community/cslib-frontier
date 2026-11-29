/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.Smoothing
public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonadaptive Relaxed Locally Decodable and Correctable Codes

This module formalizes nonadaptive standard and relaxed locally decodable codes (LDCs / RLDCs)
and locally correctable codes (LCCs / RLCCs) over arbitrary finite nonempty alphabets, together
with canonical form under perfect completeness, heavy/light coordinate smoothing, soundness
amplification, and exact nonadaptive RLDC-to-LDC / RLCC-to-LCC reductions.

A nonadaptive `q`-query relaxed decoder selects a local query set `Q ⊆ Fin n` (`|Q| ≤ q`) and a
truth table `(Q → Γ) → Option Γ`, where `none` represents the abort symbol `⊥`. Under completeness
`1 - ε` and soundness `s` at corruption radius `δ`, coordinates with query probability exceeding
`q / (δ n)` form a heavy set `H_i` of size at most `δ n`. Uniformly resampling `H_i` stays within
Hamming distance `δ n` and fools every rule whose truth table is ambiguous on the remaining light
coordinates `L_i = Fin n \ H_i` with probability at least `|Γ| ^ (-q)`. Bounding the nonsmoothable
mass by `s * |Γ| ^ q` and the corrupted-light probability by `r * q / δ` yields a nonadaptive
`q`-query standard LDC/LCC with error `ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ` at any
decoding radius `r ≥ 0`.

## Provenance

Relaxed locally decodable codes were introduced by Ben-Sasson, Goldreich, Harsha, Sudan, and
Vadhan (2006). The heavy/light coordinate smoothing reduction converting any nonadaptive `q`-query
RLDC/RLCC into a standard nonadaptive `q`-query LDC/LCC with the same query budget and degraded
error bound follows the nonadaptive smoothing argument of Gur and Lachish (2021) /
Dall'Agnol, Gur, and Lachish (2023), adapted here to explicit finite-alphabet `NonadaptiveRule`
PMFs with arbitrary completeness `1 - ε` and soundness `s`.

## Main definitions

* `Cslib.LocallyDecodable.NonadaptiveRule`: deterministic nonadaptive
  `q`-query local rule `(querySet, table)`.
* `Cslib.LocallyDecodable.IsNonadaptiveLDC`,
  `Cslib.LocallyDecodable.IsNonadaptiveLCC`,
  `Cslib.LocallyDecodable.IsNonadaptiveRLDC`,
  `Cslib.LocallyDecodable.IsNonadaptiveRLCC`: nonadaptive standard and
  relaxed locally decodable / correctable code predicates.
* `Cslib.LocallyDecodable.IsCanonicalRule`,
  `Cslib.LocallyDecodable.IsCanonicalNonadaptiveDecoder`: canonical form
  under perfect completeness.
* `Cslib.LocallyDecodable.queryProb`,
  `Cslib.LocallyDecodable.heavyCoords`,
  `Cslib.LocallyDecodable.lightCoords`,
  `Cslib.LocallyDecodable.IsSmoothable`,
  `Cslib.LocallyDecodable.IsRuleNonsmoothable`,
  `Cslib.LocallyDecodable.IsGoodLightPattern`,
  `Cslib.LocallyDecodable.derivedRule`,
  `Cslib.LocallyDecodable.heavyResample`: heavy/light coordinate
  decomposition, smoothability, derived standard local rule, and heavy-coordinate resampling.

## Main results

* `Cslib.LocallyDecodable.canonical_nonadaptive_target`,
  `Cslib.LocallyDecodable.canonical_nonadaptive_rldc`,
  `Cslib.LocallyDecodable.canonical_nonadaptive_rlcc`: every
  perfect-completeness nonadaptive relaxed decoder admits a canonical form.
* `Cslib.LocallyDecodable.card_heavyCoords_le`: at most `δ * n` coordinates
  have query probability exceeding `q / (δ * n)`.
* `Cslib.LocallyDecodable.rule_nonsmoothable_fooled_prob_ge`,
  `Cslib.LocallyDecodable.nonsmoothable_fooled_prob_ge`: heavy-coordinate
  resampling fools nonsmoothable rules with probability at least `|Γ| ^ (-q)`.
* `Cslib.LocallyDecodable.rule_nonsmoothable_mass_le`,
  `Cslib.LocallyDecodable.nonsmoothable_mass_le`: the probability mass of
  nonsmoothable rules is at most `s * |Γ| ^ q`.
* `Cslib.LocallyDecodable.corrupted_light_prob_le`: querying a corrupted
  light coordinate occurs with probability at most `r * q / δ`.
* `Cslib.LocallyDecodable.nonadaptive_relaxed_to_local_imperfect`,
  `Cslib.LocallyDecodable.nonadaptive_rldc_to_ldc`,
  `Cslib.LocallyDecodable.nonadaptive_rldc_to_ldc_binary`,
  `Cslib.LocallyDecodable.nonadaptive_rlcc_to_lcc`,
  `Cslib.LocallyDecodable.rldc_to_ldc_imperfect`,
  `Cslib.LocallyDecodable.rldc_to_ldc_imperfect_binary`,
  `Cslib.LocallyDecodable.rlcc_to_lcc_imperfect`: exact nonadaptive
  RLDC-to-LDC and RLCC-to-LCC reductions under perfect and imperfect completeness.
* `Cslib.LocallyDecodable.nonadaptive_rldc_amplification`,
  `Cslib.LocallyDecodable.nonadaptive_rlcc_amplification`: unanimous
  repetition amplifies perfect-completeness soundness from `s` to `s ^ t`.
-/

public section

open scoped ENNReal BigOperators

namespace Cslib.LocallyDecodable

/-! ### Nonadaptive local rules -/

section NonadaptiveRule

universe u v

/-- A deterministic nonadaptive `q`-query local rule: a query set `querySet ⊆ Fin n` of size at
most `q` together with a local truth table `table : (querySet → Γ) → β`. -/
@[ext]
structure NonadaptiveRule (n : ℕ) (Γ : Type u) (β : Type v) (q : ℕ) : Type (max u v) where
  /-- Set of codeword coordinates queried nonadaptively. -/
  querySet : Finset (Fin n)
  /-- Query budget bound `|querySet| ≤ q`. -/
  card_le : querySet.card ≤ q
  /-- Local decision function acting on the restriction of the received word to `querySet`. -/
  table : (querySet → Γ) → β

namespace NonadaptiveRule

/-- Evaluate a nonadaptive rule on an oracle word `y : Fin n → Γ`. -/
def eval {n q : ℕ} {Γ : Type u} {β : Type v} (r : NonadaptiveRule n Γ β q) (y : Fin n → Γ) : β :=
  r.table (fun j ↦ y j.val)

/-- Semantic evaluation of `NonadaptiveRule.eval` via `r.table`. -/
theorem eval_eq_table {n q : ℕ} {Γ : Type u} {β : Type v} (r : NonadaptiveRule n Γ β q)
    (y : Fin n → Γ) : r.eval y = r.table (fun j ↦ y j.val) := by rfl

/-- Post-compose a nonadaptive rule with `f : β → γ`. -/
def map {n q : ℕ} {Γ : Type u} {β γ : Type v} (f : β → γ)
    (r : NonadaptiveRule n Γ β q) : NonadaptiveRule n Γ γ q where
  querySet := r.querySet
  card_le := r.card_le
  table z := f (r.table z)

/-- Mapping outputs preserves the query set of a nonadaptive rule. -/
@[simp]
theorem map_querySet {n q : ℕ} {Γ : Type u} {β γ : Type v} (f : β → γ)
    (r : NonadaptiveRule n Γ β q) : (r.map f).querySet = r.querySet := by rfl

/-- Evaluating `r.map f` applies `f` to `r.eval y`. -/
@[simp]
theorem eval_map {n q : ℕ} {Γ : Type u} {β γ : Type v} (f : β → γ)
    (r : NonadaptiveRule n Γ β q) (y : Fin n → Γ) :
    (r.map f).eval y = f (r.eval y) := by rfl

/-- Two words agreeing on `r.querySet` yield the same output under `r.eval`. -/
theorem eval_eq_of_eqOn {n q : ℕ} {Γ : Type u} {β : Type v}
    (r : NonadaptiveRule n Γ β q) {y₁ y₂ : Fin n → Γ}
    (h : ∀ j ∈ r.querySet, y₁ j = y₂ j) : r.eval y₁ = r.eval y₂ := by
  simp only [eval]
  congr 1
  funext j
  exact h j.val j.property

/-- Combine `t` nonadaptive `q`-query rules into a single nonadaptive `(t * q)`-query rule
returning the `Fin t`-tuple of their outputs. -/
def tuple {n q t : ℕ} {Γ : Type u} {β : Type v}
    (rs : Fin t → NonadaptiveRule n Γ β q) : NonadaptiveRule n Γ (Fin t → β) (t * q) where
  querySet := Finset.univ.biUnion fun ℓ ↦ (rs ℓ).querySet
  card_le := by
    calc
      (Finset.univ.biUnion fun ℓ : Fin t ↦ (rs ℓ).querySet).card
          ≤ ∑ ℓ : Fin t, (rs ℓ).querySet.card := Finset.card_biUnion_le
      _ ≤ ∑ _ℓ : Fin t, q := Finset.sum_le_sum fun ℓ _ ↦ (rs ℓ).card_le
      _ = t * q := by simp
  table z ℓ :=
    (rs ℓ).table fun j ↦ z ⟨j.val, Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, j.property⟩⟩

/-- Evaluating `tuple rs` on `y` returns `fun ℓ ↦ (rs ℓ).eval y`. -/
@[simp]
theorem eval_tuple {n q t : ℕ} {Γ : Type u} {β : Type v}
    (rs : Fin t → NonadaptiveRule n Γ β q) (y : Fin n → Γ) :
    (tuple rs).eval y = fun ℓ ↦ (rs ℓ).eval y := by rfl

/-- Convert a Boolean-output `NonadaptiveRule` into a `Cslib.Code.NonadaptivePlan` by
enumerating its query set in the first `r.querySet.card` slots and leaving the remaining slots as
`none`. This connects the standard Boolean case of `NonadaptiveRule` directly to the smoothing and
decoding-matching API in `CslibFrontier.Computability.LocallyDecodable.Smoothing`. -/
noncomputable def toNonadaptivePlan {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) : Cslib.Code.NonadaptivePlan (Fin n) Γ q :=
  let e : Fin r.querySet.card ≃ r.querySet := r.querySet.equivFin.symm
  { queries := fun k =>
      if hk : k.val < r.querySet.card then some (e ⟨k.val, hk⟩).val else none
    decide := fun vals =>
      r.table fun j =>
        let idx := r.querySet.equivFin j
        (vals ⟨idx.val, lt_of_lt_of_le idx.isLt r.card_le⟩).getD (Classical.arbitrary Γ) }

/-- The queried positions of `r.toNonadaptivePlan` agree with `r.querySet`. -/
theorem querySet_toNonadaptivePlan {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) :
    r.toNonadaptivePlan.querySet = r.querySet := by
  ext j
  rw [Cslib.Code.NonadaptivePlan.mem_querySet_iff]
  constructor
  · rintro ⟨k, hk⟩
    dsimp only [toNonadaptivePlan] at hk
    split_ifs at hk with hlt
    · have hj := Option.some.inj hk
      exact hj ▸ (r.querySet.equivFin.symm ⟨k.val, hlt⟩).property
  · intro hj
    let idx := r.querySet.equivFin ⟨j, hj⟩
    refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt r.card_le⟩, ?_⟩
    dsimp only [toNonadaptivePlan]
    rw [dite_eq_left idx.isLt]
    exact congrArg some (congrArg Subtype.val (r.querySet.equivFin.symm_apply_apply ⟨j, hj⟩))

/-- Evaluating `r.toNonadaptivePlan` on any word `y` agrees with `r.eval y`. -/
theorem eval_toNonadaptivePlan {n q : ℕ} {Γ : Type} [Nonempty Γ]
    (r : NonadaptiveRule n Γ Bool q) (y : Fin n → Γ) :
    r.toNonadaptivePlan.eval y = r.eval y := by
  dsimp only [Cslib.Code.NonadaptivePlan.eval, toNonadaptivePlan, NonadaptiveRule.eval]
  congr 1
  funext j
  have hlt : (r.querySet.equivFin j).val < r.querySet.card := (r.querySet.equivFin j).isLt
  rw [dite_eq_left hlt]
  simp

/-- Equivalence identifying `NonadaptiveRule n Γ β q` with a sigma type over valid query sets. -/
def equivSigma {n q : ℕ} {Γ : Type u} {β : Type v} :
    NonadaptiveRule n Γ β q ≃ Σ Q : {Q : Finset (Fin n) // Q.card ≤ q}, (Q.val → Γ) → β where
  toFun r := ⟨⟨r.querySet, r.card_le⟩, r.table⟩
  invFun p := ⟨p.1.val, p.1.property, p.2⟩
  left_inv r := by cases r; rfl
  right_inv p := by rcases p with ⟨⟨Q, hQ⟩, f⟩; rfl

/-- Over a finite alphabet `Γ` and finite output type `β`, `NonadaptiveRule n Γ β q` is finite. -/
noncomputable instance instFintype {n q : ℕ} {Γ : Type u} {β : Type v}
    [Fintype Γ] [Fintype β] : Fintype (NonadaptiveRule n Γ β q) := by
  classical
  exact Fintype.ofEquiv _ equivSigma.symm

end NonadaptiveRule

end NonadaptiveRule

/-! ### Nonadaptive LDCs/LCCs and RLDCs/RLCCs -/

section LocalCodes

universe u

variable {n k m q : ℕ} {Γ : Type u}

/-- A nonadaptive `q`-query local decoder for `m` target coordinates over words of length `n` and
alphabet `Γ`. -/
abbrev NonadaptiveLocalDecoder (n m : ℕ) (Γ : Type u) (q : ℕ) : Type u :=
  Fin m → PMF (NonadaptiveRule n Γ Γ q)

/-- A nonadaptive `q`-query relaxed local decoder returning values in `Option Γ` (`none` represents
the abort symbol `⊥`). -/
abbrev NonadaptiveRelaxedLocalDecoder (n m : ℕ) (Γ : Type u) (q : ℕ) : Type u :=
  Fin m → PMF (NonadaptiveRule n Γ (Option Γ) q)

/-- Output distribution of a `NonadaptiveLocalDecoder` on oracle word `y` and index `i`. -/
noncomputable def evalNonadaptiveLocalDecoder (D : NonadaptiveLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) : PMF Γ :=
  (D i).map fun r ↦ r.eval y

/-- Output distribution of a `NonadaptiveRelaxedLocalDecoder` on oracle word `y` and index `i`. -/
noncomputable def evalNonadaptiveRelaxedDecoder (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) : PMF (Option Γ) :=
  (D i).map fun r ↦ r.eval y

/-- `evalNonadaptiveLocalDecoder` pushes `D i` forward along `NonadaptiveRule.eval · y`. -/
theorem evalNonadaptiveLocalDecoder_eq_map (D : NonadaptiveLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) :
    evalNonadaptiveLocalDecoder D y i = (D i).map fun r ↦ r.eval y := by rfl

/-- `evalNonadaptiveRelaxedDecoder` pushes `D i` forward along `NonadaptiveRule.eval · y`. -/
theorem evalNonadaptiveRelaxedDecoder_eq_map (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    (y : Fin n → Γ) (i : Fin m) :
    evalNonadaptiveRelaxedDecoder D y i = (D i).map fun r ↦ r.eval y := by rfl

/-- Error probability `Pr[σ ≠ a]` equals `1 - Pr[σ = a]` for any `PMF Γ`. -/
theorem toOuterMeasure_ne_toReal_eq_one_sub (p : PMF Γ) (a : Γ) :
    (p.toOuterMeasure {σ | σ ≠ a}).toReal = 1 - (p a).toReal := by
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p {σ | σ = a}
  have heq : p.toOuterMeasure {σ | σ = a} = p a := by
    have hset : ({σ : Γ | σ = a} : Set Γ) = {a} := rfl
    rw [hset, PMF.toOuterMeasure_apply_singleton]
  have hcompl : ({σ : Γ | σ = a} : Set Γ)ᶜ = {σ | σ ≠ a} := rfl
  rw [heq, hcompl] at hcomp
  linarith

/-- Nonadaptive `(q, δ, s)` local decoding predicate for a code `C : (Fin k → Γ) → (Fin n → Γ)`
and target function `target : (Fin k → Γ) → (Fin m → Γ)` (message projection for LDCs, `C` for
LCCs). -/
def IsNonadaptiveLocalTargetDecoder [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (δ s : ℝ)
    (D : NonadaptiveLocalDecoder n m Γ q) : Prop :=
  ∀ (b : Fin k → Γ) (i : Fin m) (y : Fin n → Γ),
    (hammingDist y (C b) : ℝ) ≤ δ * (n : ℝ) →
    ((evalNonadaptiveLocalDecoder D y i).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤ s

/-- Characterization of `IsNonadaptiveLocalTargetDecoder`. -/
theorem isNonadaptiveLocalTargetDecoder_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)}
    {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ} {D : NonadaptiveLocalDecoder n m Γ q} :
    IsNonadaptiveLocalTargetDecoder C target δ s D ↔
      ∀ (b : Fin k → Γ) (i : Fin m) (y : Fin n → Γ),
        (hammingDist y (C b) : ℝ) ≤ δ * (n : ℝ) →
        ((evalNonadaptiveLocalDecoder D y i).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤ s := by
  rfl

/-- Nonadaptive `(q, δ, c, s)` relaxed local decoding predicate for a code `C` and `target`. -/
structure IsNonadaptiveRelaxedTargetDecoder [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (δ c s : ℝ)
    (D : NonadaptiveRelaxedLocalDecoder n m Γ q) : Prop where
  /-- Completeness on uncorrupted codewords. -/
  completeness : ∀ (b : Fin k → Γ) (i : Fin m),
    c ≤ (evalNonadaptiveRelaxedDecoder D (C b) i (some (target b i))).toReal
  /-- Relaxed soundness on corrupted words within Hamming distance `δ n`. -/
  soundness : ∀ (b : Fin k → Γ) (i : Fin m) (y : Fin n → Γ),
    (hammingDist y (C b) : ℝ) ≤ δ * (n : ℝ) →
    ((evalNonadaptiveRelaxedDecoder D y i).toOuterMeasure
      {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none}).toReal ≤ s

/-- A code `C` is a nonadaptive `(q, δ, s)`-LDC. -/
def IsNonadaptiveLDC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ)) (q : ℕ) (δ s : ℝ) : Prop :=
  ∃ D : NonadaptiveLocalDecoder n k Γ q, IsNonadaptiveLocalTargetDecoder C (fun b i ↦ b i) δ s D

/-- A code `C` is a nonadaptive `(q, δ, s)`-LCC. -/
def IsNonadaptiveLCC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ)) (q : ℕ) (δ s : ℝ) : Prop :=
  ∃ D : NonadaptiveLocalDecoder n n Γ q, IsNonadaptiveLocalTargetDecoder C C δ s D

/-- A code `C` is a nonadaptive `(q, δ, c, s)`-RLDC. -/
def IsNonadaptiveRLDC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (q : ℕ) (δ c s : ℝ) : Prop :=
  ∃ D : NonadaptiveRelaxedLocalDecoder n k Γ q,
    IsNonadaptiveRelaxedTargetDecoder C (fun b i ↦ b i) δ c s D

/-- A code `C` is a nonadaptive `(q, δ, c, s)`-RLCC. -/
def IsNonadaptiveRLCC [DecidableEq Γ] (C : (Fin k → Γ) → (Fin n → Γ))
    (q : ℕ) (δ c s : ℝ) : Prop :=
  ∃ D : NonadaptiveRelaxedLocalDecoder n n Γ q, IsNonadaptiveRelaxedTargetDecoder C C δ c s D

/-- Characterization of `IsNonadaptiveLDC`. -/
theorem isNonadaptiveLDC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ} :
    IsNonadaptiveLDC C q δ s ↔
      ∃ D : NonadaptiveLocalDecoder n k Γ q,
        IsNonadaptiveLocalTargetDecoder C (fun b i ↦ b i) δ s D := by rfl

/-- Characterization of `IsNonadaptiveLCC`. -/
theorem isNonadaptiveLCC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ} :
    IsNonadaptiveLCC C q δ s ↔
      ∃ D : NonadaptiveLocalDecoder n n Γ q, IsNonadaptiveLocalTargetDecoder C C δ s D := by rfl

/-- Characterization of `IsNonadaptiveRLDC`. -/
theorem isNonadaptiveRLDC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ c s : ℝ} :
    IsNonadaptiveRLDC C q δ c s ↔
      ∃ D : NonadaptiveRelaxedLocalDecoder n k Γ q,
        IsNonadaptiveRelaxedTargetDecoder C (fun b i ↦ b i) δ c s D := by rfl

/-- Characterization of `IsNonadaptiveRLCC`. -/
theorem isNonadaptiveRLCC_iff [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ c s : ℝ} :
    IsNonadaptiveRLCC C q δ c s ↔
      ∃ D : NonadaptiveRelaxedLocalDecoder n n Γ q,
        IsNonadaptiveRelaxedTargetDecoder C C δ c s D := by rfl

/-! ### Canonical form under perfect completeness -/

/-- A nonadaptive rule `r` is canonical for `(C, target, i)` if on every local view
`z : r.querySet → Γ`:
1. whenever `z` is consistent with `C b`, `r.table z = some (target b i)`;
2. whenever no codeword is consistent with `z`, `r.table z = none`. -/
def IsCanonicalRule (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (i : Fin m)
    (r : NonadaptiveRule n Γ (Option Γ) q) : Prop :=
  ∀ z : r.querySet → Γ,
    (∀ b : Fin k → Γ, (∀ j : r.querySet, C b j.val = z j) → r.table z = some (target b i)) ∧
    ((¬ ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j) → r.table z = none)

/-- A nonadaptive relaxed decoder is canonical if every rule in its support is canonical. -/
def IsCanonicalNonadaptiveDecoder (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (D : NonadaptiveRelaxedLocalDecoder n m Γ q) : Prop :=
  ∀ i r, r ∈ (D i).support → IsCanonicalRule C target i r

/-- Characterization of `IsCanonicalRule`. -/
theorem isCanonicalRule_iff {C : (Fin k → Γ) → (Fin n → Γ)}
    {target : (Fin k → Γ) → (Fin m → Γ)} {i : Fin m} {r : NonadaptiveRule n Γ (Option Γ) q} :
    IsCanonicalRule C target i r ↔
      ∀ z : r.querySet → Γ,
        (∀ b : Fin k → Γ, (∀ j : r.querySet, C b j.val = z j) → r.table z = some (target b i)) ∧
        ((¬ ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j) → r.table z = none) := by rfl

/-- Characterization of `IsCanonicalNonadaptiveDecoder`. -/
theorem isCanonicalNonadaptiveDecoder_iff {C : (Fin k → Γ) → (Fin n → Γ)}
    {target : (Fin k → Γ) → (Fin m → Γ)} {D : NonadaptiveRelaxedLocalDecoder n m Γ q} :
    IsCanonicalNonadaptiveDecoder C target D ↔
      ∀ i r, r ∈ (D i).support → IsCanonicalRule C target i r := by rfl

private theorem eq_of_mem_support_of_one_le {α : Type*} {p : PMF α} {a : α}
    (h1 : 1 ≤ (p a).toReal) {x : α} (hx : x ∈ p.support) : x = a := by
  classical
  by_contra hne
  have hle : p a + p x ≤ 1 := by
    have hsum : p.toOuterMeasure ({a, x} : Set α) = p a + p x := by
      rw [PMF.toOuterMeasure_apply]
      rw [tsum_eq_sum (s := ({a, x} : Finset α)) fun b hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [Set.indicator_of_notMem, hb.1, hb.2]]
      rw [Finset.sum_pair (Ne.symm hne)]
      simp [Set.indicator]
    rw [← hsum]
    exact Cslib.Probability.PMF.toOuterMeasure_le_one p {a, x}
  have hlt_top_a : p a ≠ ⊤ := PMF.apply_ne_top p a
  have hlt_top_x : p x ≠ ⊤ := PMF.apply_ne_top p x
  have hreal : (p a).toReal + (p x).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add hlt_top_a hlt_top_x]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hxpos : 0 < (p x).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p x).mp hx) hlt_top_x
  linarith

/-- On a perfect-completeness nonadaptive relaxed decoder, every rule in the support outputs
`some (target b i)` on `C b`. -/
theorem eval_eq_some_of_perfect_completeness [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D)
    {i : Fin m} {r : NonadaptiveRule n Γ (Option Γ) q} (hr : r ∈ (D i).support)
    (b : Fin k → Γ) : r.eval (C b) = some (target b i) := by
  have hmem : r.eval (C b) ∈ (evalNonadaptiveRelaxedDecoder D (C b) i).support := by
    rw [evalNonadaptiveRelaxedDecoder_eq_map, PMF.support_map]
    exact ⟨r, hr, rfl⟩
  exact eq_of_mem_support_of_one_le (hD.completeness b i) hmem

/-- Canonical post-processing of a nonadaptive rule `r` for `(C, target, i)`. -/
noncomputable def canonicalizeRule (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (i : Fin m)
    (r : NonadaptiveRule n Γ (Option Γ) q) : NonadaptiveRule n Γ (Option Γ) q where
  querySet := r.querySet
  card_le := r.card_le
  table z := by
    classical
    exact if h : ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j
      then some (target h.choose i) else none

/-- Every perfect-completeness nonadaptive relaxed target decoder can be canonicalized without
increasing query complexity or soundness error. -/
theorem canonical_nonadaptive_target [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D) :
    ∃ D' : NonadaptiveRelaxedLocalDecoder n m Γ q,
      IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D' ∧
      IsCanonicalNonadaptiveDecoder C target D' := by
  classical
  let D' : NonadaptiveRelaxedLocalDecoder n m Γ q := fun i ↦
    (D i).map (canonicalizeRule C target i)
  have hcanon_rule (i : Fin m) (r : NonadaptiveRule n Γ (Option Γ) q) (hr : r ∈ (D i).support) :
      IsCanonicalRule C target i (canonicalizeRule C target i r) := by
    rw [isCanonicalRule_iff]
    intro z
    constructor
    · intro b hb
      have hex : ∃ b' : Fin k → Γ, ∀ j : r.querySet, C b' j.val = z j := ⟨b, hb⟩
      have htab : (canonicalizeRule C target i r).table z = some (target hex.choose i) := by
        simp only [canonicalizeRule, hex, ↓reduceDIte]
      rw [htab]
      have h1 : r.eval (C hex.choose) = some (target hex.choose i) :=
        eval_eq_some_of_perfect_completeness hD hr hex.choose
      have h2 : r.eval (C b) = some (target b i) :=
        eval_eq_some_of_perfect_completeness hD hr b
      have heq : r.eval (C hex.choose) = r.eval (C b) :=
        r.eval_eq_of_eqOn fun j hj ↦ (hex.choose_spec ⟨j, hj⟩).trans (hb ⟨j, hj⟩).symm
      exact h1.symm.trans (heq.trans h2)
    · intro hno
      have hno' : ¬ ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j := hno
      change (if h : ∃ b : Fin k → Γ, ∀ j : r.querySet, C b j.val = z j
        then some (target h.choose i) else none) = none
      simp only [hno', ↓reduceDIte]
  refine ⟨D', ⟨?_, ?_⟩, ?_⟩
  · intro b i
    have hmap : evalNonadaptiveRelaxedDecoder D' (C b) i = PMF.pure (some (target b i)) := by
      have hconst : ∀ r ∈ (D i).support, (canonicalizeRule C target i r).eval (C b) =
          some (target b i) := fun r hr ↦ by
        rw [NonadaptiveRule.eval_eq_table]
        exact (isCanonicalRule_iff.mp (hcanon_rule i r hr) (fun j ↦ C b j.val)).1 b (fun _ ↦ rfl)
      ext o
      rw [evalNonadaptiveRelaxedDecoder_eq_map]
      dsimp only [D']
      rw [PMF.map_comp, PMF.map_apply, PMF.pure_apply]
      by_cases ho : o = some (target b i)
      · subst ho
        simp only [↓reduceIte]
        rw [← PMF.tsum_coe (D i)]
        refine tsum_congr fun r ↦ ?_
        by_cases hr : r ∈ (D i).support
        · simp [hconst r hr]
        · simp [((D i).apply_eq_zero_iff r).mpr hr]
      · simp only [ho, ↓reduceIte]
        refine tsum_eq_zero_iff.mpr fun r ↦ ?_
        by_cases hr : r ∈ (D i).support
        · simp [hconst r hr, ho]
        · simp [((D i).apply_eq_zero_iff r).mpr hr]
    rw [hmap]
    simp
  · intro b i y hy
    have hle : (evalNonadaptiveRelaxedDecoder D' y i).toOuterMeasure
        {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} ≤
        (evalNonadaptiveRelaxedDecoder D y i).toOuterMeasure
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} := by
      simp only [evalNonadaptiveRelaxedDecoder_eq_map, D', PMF.map_comp,
        PMF.toOuterMeasure_map_apply]
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun r ↦ ?_
      by_cases hr : r ∈ (D i).support
      · by_cases hbad : (canonicalizeRule C target i r).eval y ≠ some (target b i) ∧
            (canonicalizeRule C target i r).eval y ≠ none
        · have hex : ∃ b' : Fin k → Γ, ∀ j : r.querySet, C b' j.val = y j.val := by
            by_contra hno
            have hnone := (isCanonicalRule_iff.mp (hcanon_rule i r hr) (fun j ↦ y j.val)).2 hno
            rw [← NonadaptiveRule.eval_eq_table] at hnone
            exact hbad.2 hnone
          rcases hex with ⟨b', hb'⟩
          have hcan : (canonicalizeRule C target i r).eval y = some (target b' i) := by
            rw [NonadaptiveRule.eval_eq_table]
            exact (isCanonicalRule_iff.mp (hcanon_rule i r hr) (fun j ↦ y j.val)).1 b' hb'
          have horig : r.eval y = some (target b' i) := by
            have heq : r.eval y = r.eval (C b') :=
              r.eval_eq_of_eqOn fun j hj ↦ (hb' ⟨j, hj⟩).symm
            exact heq.trans (eval_eq_some_of_perfect_completeness hD hr b')
          have hbad' : r.eval y ≠ some (target b i) ∧ r.eval y ≠ none := by
            rw [horig, ← hcan]
            exact hbad
          simp [Set.indicator, hbad, hbad']
        · simp [Set.indicator, hbad]
      · simp [Set.indicator, ((D i).apply_eq_zero_iff r).mpr hr]
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle).trans
      (hD.soundness b i y hy)
  · rw [isCanonicalNonadaptiveDecoder_iff]
    intro i r' hr'
    dsimp only [D'] at hr'
    rw [PMF.support_map] at hr'
    rcases hr' with ⟨r, hr, rfl⟩
    exact hcanon_rule i r hr

/-- Every nonadaptive `(q, δ, 1, s)`-RLDC admits a canonical nonadaptive `(q, δ, 1, s)`-RLDC
decoder. -/
theorem canonical_nonadaptive_rldc [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ}
    (h : IsNonadaptiveRLDC C q δ 1 s) :
    ∃ D : NonadaptiveRelaxedLocalDecoder n k Γ q,
      IsNonadaptiveRelaxedTargetDecoder C (fun b i ↦ b i) δ 1 s D ∧
      IsCanonicalNonadaptiveDecoder C (fun b i ↦ b i) D :=
  let ⟨_, hD⟩ := isNonadaptiveRLDC_iff.mp h
  canonical_nonadaptive_target hD

/-- Every nonadaptive `(q, δ, 1, s)`-RLCC admits a canonical nonadaptive `(q, δ, 1, s)`-RLCC
decoder. -/
theorem canonical_nonadaptive_rlcc [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)} {δ s : ℝ}
    (h : IsNonadaptiveRLCC C q δ 1 s) :
    ∃ D : NonadaptiveRelaxedLocalDecoder n n Γ q,
      IsNonadaptiveRelaxedTargetDecoder C C δ 1 s D ∧
      IsCanonicalNonadaptiveDecoder C C D :=
  let ⟨_, hD⟩ := isNonadaptiveRLCC_iff.mp h
  canonical_nonadaptive_target hD

/-! ### Heavy/light coordinates, smoothability, and derived local rules -/

/-- Query probability `p_i(j) = Pr_{r ~ D i}[j ∈ r.querySet]`. -/
noncomputable def queryProb (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    (i : Fin m) (j : Fin n) : ℝ :=
  ((D i).toOuterMeasure {r | j ∈ r.querySet}).toReal

/-- Formula for `queryProb` as an outer measure probability. -/
theorem queryProb_eq_toOuterMeasure (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    (i : Fin m) (j : Fin n) :
    queryProb D i j = ((D i).toOuterMeasure {r | j ∈ r.querySet}).toReal := by rfl

/-- Heavy coordinates `H_i = {j : Fin n | q / (δ * n) < p_i(j)}`. -/
noncomputable def heavyCoords (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ (q : ℝ) / (δ * (n : ℝ)) < queryProb D i j

/-- Light coordinates `L_i = Fin n \ H_i`. -/
noncomputable def lightCoords (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) : Finset (Fin n) :=
  Finset.univ \ heavyCoords D δ i

/-- Membership in `heavyCoords`. -/
theorem mem_heavyCoords_iff (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (j : Fin n) :
    j ∈ heavyCoords D δ i ↔ (q : ℝ) / (δ * (n : ℝ)) < queryProb D i j := by
  classical
  simp [heavyCoords]

/-- Membership in `lightCoords`. -/
theorem mem_lightCoords_iff (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (j : Fin n) :
    j ∈ lightCoords D δ i ↔ queryProb D i j ≤ (q : ℝ) / (δ * (n : ℝ)) := by
  classical
  simp [lightCoords, mem_heavyCoords_iff]

/-- Heavy subset `Q ∩ H_i`. -/
noncomputable def heavySub (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (Q : Finset (Fin n)) : Finset (Fin n) :=
  Q ∩ heavyCoords D δ i

/-- Light subset `Q ∩ L_i`. -/
noncomputable def lightSub (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (Q : Finset (Fin n)) : Finset (Fin n) :=
  Q ∩ lightCoords D δ i

/-- `lightCoords` is the complement of `heavyCoords`. -/
theorem lightCoords_eq_sdiff (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ) (i : Fin m) :
    lightCoords D δ i = Finset.univ \ heavyCoords D δ i := by rfl

/-- `heavySub` is `Q ∩ heavyCoords D δ i`. -/
theorem heavySub_eq_inter (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (Q : Finset (Fin n)) :
    heavySub D δ i Q = Q ∩ heavyCoords D δ i := by rfl

/-- `lightSub` is `Q ∩ lightCoords D δ i`. -/
theorem lightSub_eq_inter (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (δ : ℝ)
    (i : Fin m) (Q : Finset (Fin n)) :
    lightSub D δ i Q = Q ∩ lightCoords D δ i := by rfl

/-- Sum of query probabilities over all coordinates is at most `q`. -/
theorem sum_queryProb_le [Finite Γ] (D : NonadaptiveRelaxedLocalDecoder n m Γ q) (i : Fin m) :
    ∑ j : Fin n, queryProb D i j ≤ (q : ℝ) := by
  classical
  let := Fintype.ofFinite Γ
  have hprob (j : Fin n) : queryProb D i j =
      ∑ r : NonadaptiveRule n Γ (Option Γ) q,
        ((D i) r).toReal * if j ∈ r.querySet then (1 : ℝ) else 0 := by
    simpa [queryProb] using
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite (D i) {r | j ∈ r.querySet}
  simp_rw [hprob]
  rw [Finset.sum_comm]
  calc
    ∑ r : NonadaptiveRule n Γ (Option Γ) q,
        ∑ j : Fin n, ((D i) r).toReal * (if j ∈ r.querySet then (1 : ℝ) else 0)
        = ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * (r.querySet.card : ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          simp
    _ ≤ ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * (q : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r.card_le) ENNReal.toReal_nonneg
    _ = (q : ℝ) := by
          rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- The number of heavy coordinates is at most `δ * n`. -/
theorem card_heavyCoords_le [Finite Γ] (D : NonadaptiveRelaxedLocalDecoder n m Γ q)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin m) :
    ((heavyCoords D δ i).card : ℝ) ≤ δ * (n : ℝ) := by
  classical
  set H := heavyCoords D δ i
  rcases H.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hδ.le (Nat.cast_nonneg n)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by
      obtain ⟨j, _⟩ := hNe
      exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
    have hsumH : ∑ j ∈ H, queryProb D i j ≤ (q : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
        fun _ _ _ ↦ ENNReal.toReal_nonneg).trans (sum_queryProb_le D i)
    have hlt : (H.card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) < (q : ℝ) := by
      have h1 := Finset.sum_lt_sum_of_nonempty hNe fun j hj ↦ (mem_heavyCoords_iff D δ i j).mp hj
      simpa only [Finset.sum_const, nsmul_eq_mul] using h1.trans_le hsumH
    have hdn : 0 < δ * (n : ℝ) := mul_pos hδ hn_pos
    have hmul : (H.card : ℝ) * (q : ℝ) < (q : ℝ) * (δ * (n : ℝ)) := by
      have heq : (H.card : ℝ) * (q : ℝ) =
          (H.card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) * (δ * (n : ℝ)) := by
        field_simp [hdn.ne']
      rw [heq]
      exact mul_lt_mul_of_pos_right hlt hdn
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) q) with hq0 | hqpos
      · exfalso
        rw [← hq0] at hmul
        linarith
      · exact hqpos
    exact (lt_of_mul_lt_mul_left (by linarith : (q : ℝ) * (H.card : ℝ) < (q : ℝ) * (δ * (n : ℝ)))
      hq_pos.le).le

/-- Codeword-relative smoothability: relative to light set `L`, query set `Q` is `(i, b)`-smoothable
if `C b` restricted to `Q ∩ L` uniquely determines `target b i` among all codewords. -/
def IsSmoothable (C : (Fin k → Γ) → (Fin n → Γ)) (target : (Fin k → Γ) → (Fin m → Γ))
    (L : Finset (Fin n)) (i : Fin m) (b : Fin k → Γ) (Q : Finset (Fin n)) : Prop :=
  ∀ b' : Fin k → Γ, (∀ j ∈ Q ∩ L, C b' j = C b j) → target b' i = target b i

/-- Codeword-relative nonsmoothability: some codeword `C b'` agrees with `C b` on `Q ∩ L` while
`target b' i ≠ target b i`. -/
def IsNonsmoothable (C : (Fin k → Γ) → (Fin n → Γ)) (target : (Fin k → Γ) → (Fin m → Γ))
    (L : Finset (Fin n)) (i : Fin m) (b : Fin k → Γ) (Q : Finset (Fin n)) : Prop :=
  ∃ b' : Fin k → Γ, (∀ j ∈ Q ∩ L, C b' j = C b j) ∧ target b' i ≠ target b i

/-- Characterization of `IsSmoothable`. -/
theorem isSmoothable_iff {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)}
    {L : Finset (Fin n)} {i : Fin m} {b : Fin k → Γ} {Q : Finset (Fin n)} :
    IsSmoothable C target L i b Q ↔
      ∀ b' : Fin k → Γ, (∀ j ∈ Q ∩ L, C b' j = C b j) → target b' i = target b i := by rfl

/-- Characterization of `IsNonsmoothable`. -/
theorem isNonsmoothable_iff {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)}
    {L : Finset (Fin n)} {i : Fin m} {b : Fin k → Γ} {Q : Finset (Fin n)} :
    IsNonsmoothable C target L i b Q ↔
      ∃ b' : Fin k → Γ, (∀ j ∈ Q ∩ L, C b' j = C b j) ∧ target b' i ≠ target b i := by rfl

/-- `IsNonsmoothable` is the negation of `IsSmoothable`. -/
theorem isNonsmoothable_iff_not_isSmoothable (C : (Fin k → Γ) → (Fin n → Γ))
    (target : (Fin k → Γ) → (Fin m → Γ)) (L : Finset (Fin n)) (i : Fin m)
    (b : Fin k → Γ) (Q : Finset (Fin n)) :
    IsNonsmoothable C target L i b Q ↔ ¬ IsSmoothable C target L i b Q := by
  simp [IsNonsmoothable, IsSmoothable]

/-- Truth-table-level nonsmoothability (without requiring canonicality or perfect completeness):
rule `r` admits a completion `z` agreeing with `C b` on `r.querySet ∩ L` whose output `r.table z`
is a symbol `σ ≠ target b i`. -/
def IsRuleNonsmoothable (C : (Fin k → Γ) → (Fin n → Γ)) (target : (Fin k → Γ) → (Fin m → Γ))
    (L : Finset (Fin n)) (i : Fin m) (b : Fin k → Γ)
    (r : NonadaptiveRule n Γ (Option Γ) q) : Prop :=
  ∃ z : r.querySet → Γ,
    (∀ j : r.querySet, j.val ∈ L → z j = C b j.val) ∧
    ∃ σ : Γ, σ ≠ target b i ∧ r.table z = some σ

/-- Characterization of `IsRuleNonsmoothable`. -/
theorem isRuleNonsmoothable_iff {C : (Fin k → Γ) → (Fin n → Γ)}
    {target : (Fin k → Γ) → (Fin m → Γ)} {L : Finset (Fin n)} {i : Fin m} {b : Fin k → Γ}
    {r : NonadaptiveRule n Γ (Option Γ) q} :
    IsRuleNonsmoothable C target L i b r ↔
      ∃ z : r.querySet → Γ,
        (∀ j : r.querySet, j.val ∈ L → z j = C b j.val) ∧
        ∃ σ : Γ, σ ≠ target b i ∧ r.table z = some σ := by rfl

/-- A light pattern `a` on `r.querySet ∩ L` is *good* with unique symbol `σ` under local rule `r`
if at least one completion yields `some σ` and every completion yields `some σ` or `none`. -/
def IsGoodLightPattern (L : Finset (Fin n)) (r : NonadaptiveRule n Γ (Option Γ) q)
    (a : ∀ j : Fin n, j ∈ r.querySet ∩ L → Γ) (σ : Γ) : Prop :=
  (∃ z : r.querySet → Γ,
    (∀ j (hj : j ∈ r.querySet ∩ L), z ⟨j, (Finset.mem_inter.mp hj).1⟩ = a j hj) ∧
    r.table z = some σ) ∧
  (∀ z : r.querySet → Γ,
    (∀ j (hj : j ∈ r.querySet ∩ L), z ⟨j, (Finset.mem_inter.mp hj).1⟩ = a j hj) →
    r.table z = some σ ∨ r.table z = none)

/-- Characterization of `IsGoodLightPattern`. -/
theorem isGoodLightPattern_iff {L : Finset (Fin n)} {r : NonadaptiveRule n Γ (Option Γ) q}
    {a : ∀ j : Fin n, j ∈ r.querySet ∩ L → Γ} {σ : Γ} :
    IsGoodLightPattern L r a σ ↔
      (∃ z : r.querySet → Γ,
        (∀ j (hj : j ∈ r.querySet ∩ L), z ⟨j, (Finset.mem_inter.mp hj).1⟩ = a j hj) ∧
        r.table z = some σ) ∧
      (∀ z : r.querySet → Γ,
        (∀ j (hj : j ∈ r.querySet ∩ L), z ⟨j, (Finset.mem_inter.mp hj).1⟩ = a j hj) →
        r.table z = some σ ∨ r.table z = none) := by rfl

/-- Any two symbols witnessing `IsGoodLightPattern` for the same light pattern must be equal. -/
theorem IsGoodLightPattern.unique {L : Finset (Fin n)}
    {r : NonadaptiveRule n Γ (Option Γ) q}
    {a : ∀ j : Fin n, j ∈ r.querySet ∩ L → Γ} {σ₁ σ₂ : Γ}
    (h₁ : IsGoodLightPattern L r a σ₁) (h₂ : IsGoodLightPattern L r a σ₂) : σ₁ = σ₂ := by
  rcases h₁.1 with ⟨z, hz, htab⟩
  rcases h₂.2 z hz with hsome | hnone
  · exact Option.some.inj (htab.symm.trans hsome)
  · cases htab.symm.trans hnone

/-- Derived nonadaptive standard local rule with fallback symbol `u`: outputs the unique symbol
`σ` if the observed light pattern is good, and `u` otherwise. -/
noncomputable def derivedRule (L : Finset (Fin n)) (r : NonadaptiveRule n Γ (Option Γ) q)
    (u : Γ) : NonadaptiveRule n Γ Γ q where
  querySet := r.querySet
  card_le := r.card_le
  table z := by
    classical
    let a : ∀ j : Fin n, j ∈ r.querySet ∩ L → Γ := fun j hj ↦ z ⟨j, (Finset.mem_inter.mp hj).1⟩
    exact if h : ∃ σ : Γ, IsGoodLightPattern L r a σ then h.choose else u

/-- `derivedRule` preserves the query set. -/
@[simp]
theorem derivedRule_querySet (L : Finset (Fin n)) (r : NonadaptiveRule n Γ (Option Γ) q) (u : Γ) :
    (derivedRule L r u).querySet = r.querySet := by rfl

/-- When the light pattern of `y` on `r.querySet ∩ L` is good with symbol `σ`, `derivedRule`
outputs `σ`. -/
theorem derivedRule_eval_of_isGoodLightPattern {L : Finset (Fin n)}
    {r : NonadaptiveRule n Γ (Option Γ) q} {y : Fin n → Γ} {σ : Γ}
    (hgood : IsGoodLightPattern L r (fun j _ ↦ y j) σ) (u : Γ) :
    (derivedRule L r u).eval y = σ := by
  classical
  have hex : ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ := ⟨σ, hgood⟩
  change (if h : ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ then h.choose else u) = σ
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.unique hgood

/-- When the light pattern of `y` on `r.querySet ∩ L` is not good for any symbol, `derivedRule`
outputs the fallback symbol `u`. -/
theorem derivedRule_eval_of_not_exists_isGoodLightPattern {L : Finset (Fin n)}
    {r : NonadaptiveRule n Γ (Option Γ) q} {y : Fin n → Γ}
    (hbad : ¬ ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ) (u : Γ) :
    (derivedRule L r u).eval y = u := by
  classical
  change (if h : ∃ τ : Γ, IsGoodLightPattern L r (fun j _ ↦ y j) τ then h.choose else u) = u
  simp only [hbad, ↓reduceDIte]

/-! ### Heavy-coordinate resampling and core smoothing bounds -/

/-- Resample coordinates in `H` independently and uniformly from `Γ`, leaving all coordinates
outside `H` equal to `c`. -/
noncomputable def heavyResample [Fintype Γ] [Nonempty Γ]
    (H : Finset (Fin n)) (c : Fin n → Γ) : PMF (Fin n → Γ) :=
  Cslib.Probability.PMF.pi fun j : Fin n ↦
    if j ∈ H then Cslib.Probability.PMF.uniformOfFintype Γ else PMF.pure (c j)

/-- Every word in the support of `heavyResample H c` agrees with `c` outside `H`, hence lies
within Hamming distance `|H|` of `c`. -/
theorem hammingDist_le_of_mem_support_heavyResample [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {H : Finset (Fin n)} {c w : Fin n → Γ} (hw : w ∈ (heavyResample H c).support) :
    hammingDist w c ≤ H.card := by
  refine Finset.card_le_card fun j hj ↦ ?_
  have hne : w j ≠ c j := (Finset.mem_filter.mp hj).2
  by_contra hjH
  have hsupp := (Cslib.Probability.PMF.mem_support_pi_iff _ w).mp hw j
  simp only [hjH, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hsupp
  exact hne hsupp

private theorem heavyResample_match_prob [Fintype Γ] [Nonempty Γ]
    (H Q : Finset (Fin n)) (c : Fin n → Γ) (z : Q → Γ)
    (hagree : ∀ j : Q, j.val ∉ H → z j = c j.val) :
    ((heavyResample H c).toOuterMeasure {w | ∀ j : Q, w j.val = z j}).toReal =
      (Fintype.card Γ : ℝ)⁻¹ ^ (Q ∩ H).card := by
  classical
  let p : Fin n → PMF Γ := fun j ↦
    if j ∈ H then Cslib.Probability.PMF.uniformOfFintype Γ else PMF.pure (c j)
  let S : Fin n → Set Γ := fun j ↦ if hj : j ∈ Q then {z ⟨j, hj⟩} else Set.univ
  have hset : ({w : Fin n → Γ | ∀ j : Q, w j.val = z j} : Set (Fin n → Γ)) =
      {w | ∀ j : Fin n, w j ∈ S j} := by
    ext w
    simp only [Set.mem_ofPred_eq, S]
    constructor
    · intro h j
      split_ifs with hj
      · exact h ⟨j, hj⟩
      · trivial
    · intro h j
      simpa [j.property] using h j.val
  rw [heavyResample, hset, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hprod :
      ∑ w : Fin n → Γ, (Cslib.Probability.PMF.pi p w).toReal *
        (if w ∈ {w | ∀ j : Fin n, w j ∈ S j} then (1 : ℝ) else 0) =
      ∏ j : Fin n, ((p j).toOuterMeasure (S j)).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
    congr 1
    simp only [Set.mem_ofPred_eq]
    by_cases hall : ∀ j, w j ∈ S j
    · simp [hall]
    · simp only [hall, ↓reduceIte]
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])).symm
  rw [hprod]
  have hterm (j : Fin n) :
      ((p j).toOuterMeasure (S j)).toReal =
      if j ∈ Q ∩ H then (Fintype.card Γ : ℝ)⁻¹ else 1 := by
    by_cases hjQ : j ∈ Q
    · by_cases hjH : j ∈ H
      · have hjQH : j ∈ Q ∩ H := Finset.mem_inter.mpr ⟨hjQ, hjH⟩
        simp only [p, S, hjH, ↓reduceIte, hjQ, ↓reduceDIte, hjQH,
          PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.uniformOfFintype_apply,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · have hjQH : j ∉ Q ∩ H := fun h ↦ hjH (Finset.mem_inter.mp h).2
        have hzc : z ⟨j, hjQ⟩ = c j := hagree ⟨j, hjQ⟩ hjH
        simp only [p, S, hjH, ↓reduceIte, hjQ, ↓reduceDIte, hjQH,
          PMF.toOuterMeasure_apply_singleton, hzc, PMF.pure_apply_self, ENNReal.toReal_one]
    · have hjQH : j ∉ Q ∩ H := fun h ↦ hjQ (Finset.mem_inter.mp h).1
      simp only [S, hjQ, ↓reduceDIte, hjQH, ↓reduceIte]
      rw [PMF.toOuterMeasure_apply]
      simp only [Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- If `r` is rule-nonsmoothable for `(i, b)` relative to `L = Finset.univ \ H`, then resampling
`H` fools `r` with probability at least `|Γ| ^ (-q)`. -/
theorem rule_nonsmoothable_fooled_prob_ge [Fintype Γ] [Nonempty Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)}
    (H : Finset (Fin n)) (i : Fin m) (b : Fin k → Γ)
    {r : NonadaptiveRule n Γ (Option Γ) q}
    (hns : IsRuleNonsmoothable C target (Finset.univ \ H) i b r) :
    (Fintype.card Γ : ℝ)⁻¹ ^ q ≤
      ((heavyResample H (C b)).toOuterMeasure
        {w | r.eval w ≠ some (target b i) ∧ r.eval w ≠ none}).toReal := by
  rcases isRuleNonsmoothable_iff.mp hns with ⟨z, hz, σ, hσne, htab⟩
  have hagree : ∀ j : r.querySet, j.val ∉ H → z j = C b j.val := fun j hjH ↦
    hz j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjH⟩)
  have hmatch := heavyResample_match_prob H r.querySet (C b) z hagree
  have hpow : (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ (Fintype.card Γ : ℝ)⁻¹ ^ (r.querySet ∩ H).card := by
    have hcard_le : (r.querySet ∩ H).card ≤ q :=
      (Finset.card_le_card Finset.inter_subset_left).trans r.card_le
    have hle1 : (Fintype.card Γ : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    exact pow_le_pow_of_le_one (by positivity) hle1 hcard_le
  refine hpow.trans (hmatch.symm.trans_le ?_)
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine (heavyResample H (C b)).toOuterMeasure.mono fun w hw ↦ ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  have heval : r.eval w = some σ := by
    rw [NonadaptiveRule.eval_eq_table]
    have hfun : (fun j : r.querySet ↦ w j.val) = z := funext hw
    rw [hfun, htab]
  rw [heval]
  exact ⟨fun h ↦ hσne (Option.some.inj h), by simp⟩

/-- For a canonical rule `r` and an `(i, b)`-nonsmoothable query set `r.querySet`, resampling `H`
fools `r` with probability at least `|Γ| ^ (-|r.querySet ∩ H|) ≥ |Γ| ^ (-q)`. -/
theorem nonsmoothable_fooled_prob_ge [Fintype Γ] [Nonempty Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)}
    (H : Finset (Fin n)) (i : Fin m) (b : Fin k → Γ)
    {r : NonadaptiveRule n Γ (Option Γ) q}
    (hcanon : IsCanonicalRule C target i r)
    (hns : IsNonsmoothable C target (Finset.univ \ H) i b r.querySet) :
    (Fintype.card Γ : ℝ)⁻¹ ^ (r.querySet ∩ H).card ≤
      ((heavyResample H (C b)).toOuterMeasure
        {w | r.eval w ≠ some (target b i) ∧ r.eval w ≠ none}).toReal ∧
    (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ (Fintype.card Γ : ℝ)⁻¹ ^ (r.querySet ∩ H).card := by
  rcases isNonsmoothable_iff.mp hns with ⟨b'', hb'', hne⟩
  let z : r.querySet → Γ := fun j ↦ C b'' j.val
  have hagree : ∀ j : r.querySet, j.val ∉ H → z j = C b j.val := fun j hjH ↦
    hb'' j.val (Finset.mem_inter.mpr ⟨j.property, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjH⟩⟩)
  have htab : r.table z = some (target b'' i) :=
    (isCanonicalRule_iff.mp hcanon z).1 b'' (fun _ ↦ rfl)
  have hmatch := heavyResample_match_prob H r.querySet (C b) z hagree
  have hpow : (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ (Fintype.card Γ : ℝ)⁻¹ ^ (r.querySet ∩ H).card := by
    have hcard_le : (r.querySet ∩ H).card ≤ q :=
      (Finset.card_le_card Finset.inter_subset_left).trans r.card_le
    have hle1 : (Fintype.card Γ : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    exact pow_le_pow_of_le_one (by positivity) hle1 hcard_le
  refine ⟨hmatch.symm.trans_le ?_, hpow⟩
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine (heavyResample H (C b)).toOuterMeasure.mono fun w hw ↦ ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  have heval : r.eval w = some (target b'' i) := by
    rw [NonadaptiveRule.eval_eq_table]
    have hfun : (fun j : r.querySet ↦ w j.val) = z := funext hw
    rw [hfun, htab]
  rw [heval]
  exact ⟨fun h ↦ hne (Option.some.inj h), by simp⟩

/-- General nonsmoothable-mass bound (for arbitrary completeness `c`, without canonicality):
`Pr_{r ~ D i}[IsRuleNonsmoothable C target L_i i b r] ≤ s * |Γ| ^ q`. -/
theorem rule_nonsmoothable_mass_le [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ c s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ c s D)
    (hδ : 0 < δ) (i : Fin m) (b : Fin k → Γ) :
    ((D i).toOuterMeasure
      {r | IsRuleNonsmoothable C target (lightCoords D δ i) i b r}).toReal ≤
        s * (Fintype.card Γ : ℝ) ^ q := by
  classical
  set H := heavyCoords D δ i
  set L := lightCoords D δ i
  have hL_eq : L = Finset.univ \ H := lightCoords_eq_sdiff D δ i
  let μ := heavyResample H (C b)
  let bad (r : NonadaptiveRule n Γ (Option Γ) q) (w : Fin n → Γ) : ℝ :=
    if r.eval w ≠ some (target b i) ∧ r.eval w ≠ none then 1 else 0
  have hHcard : (H.card : ℝ) ≤ δ * (n : ℝ) := card_heavyCoords_le D hδ i
  have hupper : ∑ w : Fin n → Γ, (μ w).toReal *
      ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w ≤ s := by
    calc
      ∑ w : Fin n → Γ, (μ w).toReal *
          ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w
          ≤ ∑ w : Fin n → Γ, (μ w).toReal * s := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            by_cases hw : w ∈ μ.support
            · have hdist : (hammingDist w (C b) : ℝ) ≤ δ * (n : ℝ) :=
                (Nat.cast_le.mpr (hammingDist_le_of_mem_support_heavyResample hw)).trans hHcard
              have hsnd :
                  ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w ≤ s := by
                have hmeas : ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w =
                    ((evalNonadaptiveRelaxedDecoder D w i).toOuterMeasure
                      {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none}).toReal := by
                  simp only [evalNonadaptiveRelaxedDecoder_eq_map, PMF.toOuterMeasure_map_apply]
                  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  simp [bad]
                rw [hmeas]
                exact hD.soundness b i w hdist
              exact mul_le_mul_of_nonneg_left hsnd ENNReal.toReal_nonneg
            · simp [(μ.apply_eq_zero_iff w).mpr hw]
      _ = s := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hlower :
      ((D i).toOuterMeasure {r | IsRuleNonsmoothable C target L i b r}).toReal *
        (Fintype.card Γ : ℝ)⁻¹ ^ q ≤
      ∑ w : Fin n → Γ, (μ w).toReal *
        ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w := by
    have hswap :
        ∑ w : Fin n → Γ, (μ w).toReal *
          ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal * bad r w =
        ∑ r : NonadaptiveRule n Γ (Option Γ) q, ((D i) r).toReal *
          ∑ w : Fin n → Γ, (μ w).toReal * bad r w := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hswap, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hns : IsRuleNonsmoothable C target L i b r
    · simp only [hns, ↓reduceIte, mul_one]
      have hfool : (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ ∑ w : Fin n → Γ, (μ w).toReal * bad r w := by
        have hmeas : ∑ w : Fin n → Γ, (μ w).toReal * bad r w =
            (μ.toOuterMeasure {w | r.eval w ≠ some (target b i) ∧ r.eval w ≠ none}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp [bad]
        rw [hmeas]
        exact rule_nonsmoothable_fooled_prob_ge H i b (hL_eq ▸ hns)
      exact mul_le_mul_of_nonneg_left hfool ENNReal.toReal_nonneg
    · simp only [hns, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by dsimp [bad]; positivity)
  have hcomb : ((D i).toOuterMeasure {r | IsRuleNonsmoothable C target L i b r}).toReal *
      (Fintype.card Γ : ℝ)⁻¹ ^ q ≤ s := hlower.trans hupper
  have hpos : (0 : ℝ) < (Fintype.card Γ : ℝ) ^ q := by
    have : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hmul := mul_le_mul_of_nonneg_right hcomb hpos.le
  have hcancel : (Fintype.card Γ : ℝ)⁻¹ ^ q * (Fintype.card Γ : ℝ) ^ q = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_pow]
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hmul

/-- For a canonical nonadaptive `(q, δ, 1, s)`-RLDC/RLCC decoder `D`,
`Pr_{r ~ D i}[r.querySet is (i, b)-nonsmoothable] ≤ s * |Γ| ^ q`. -/
theorem nonsmoothable_mass_le [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D)
    (hcanon : IsCanonicalNonadaptiveDecoder C target D)
    (hδ : 0 < δ) (i : Fin m) (b : Fin k → Γ) :
    ((D i).toOuterMeasure
      {r | IsNonsmoothable C target (lightCoords D δ i) i b r.querySet}).toReal ≤
        s * (Fintype.card Γ : ℝ) ^ q := by
  refine le_trans ?_ (rule_nonsmoothable_mass_le hD hδ i b)
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun r ↦ ?_
  by_cases hr : r ∈ (D i).support
  · by_cases hns : IsNonsmoothable C target (lightCoords D δ i) i b r.querySet
    · have hrns : IsRuleNonsmoothable C target (lightCoords D δ i) i b r := by
        rw [isRuleNonsmoothable_iff]
        rcases isNonsmoothable_iff.mp hns with ⟨b', hb', hne⟩
        have hcr := isCanonicalNonadaptiveDecoder_iff.mp hcanon i r hr
        refine ⟨fun j ↦ C b' j.val, fun j hj ↦ hb' j.val (Finset.mem_inter.mpr ⟨j.property, hj⟩),
          target b' i, hne, (isCanonicalRule_iff.mp hcr (fun j ↦ C b' j.val)).1 b' (fun _ ↦ rfl)⟩
      simp [Set.indicator, hns, hrns]
    · simp [Set.indicator, hns]
  · simp [Set.indicator, ((D i).apply_eq_zero_iff r).mpr hr]

/-- For any corruption set `Err ⊆ Fin n` with `|Err| ≤ r * n`, the probability that a random
query set contains a corrupted light coordinate is at most `r * q / δ`. -/
theorem corrupted_light_prob_le [Finite Γ]
    (D : NonadaptiveRelaxedLocalDecoder n m Γ q) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (i : Fin m) (Err : Finset (Fin n)) (hErr : (Err.card : ℝ) ≤ r * (n : ℝ)) :
    ((D i).toOuterMeasure
      {rule | (lightSub D δ i rule.querySet ∩ Err).Nonempty}).toReal ≤
        r * (q : ℝ) / δ := by
  classical
  let := Fintype.ofFinite Γ
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hEmpty : Err = ∅ := Finset.eq_empty_of_isEmpty Err
    subst hEmpty
    have h0 : ({rule : NonadaptiveRule 0 Γ (Option Γ) q |
        (lightSub D δ i rule.querySet ∩ ∅).Nonempty} : Set _) = ∅ := by
      ext rule
      simp only [Finset.inter_empty, Finset.not_nonempty_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false]
    rw [h0, PMF.toOuterMeasure_apply]
    simp only [Set.mem_empty_iff_false, not_false_eq_true, Set.indicator_of_notMem, tsum_fintype,
      Finset.sum_const_zero, ENNReal.toReal_zero]
    positivity
  · have hmarkov :
        ((D i).toOuterMeasure
          {rule | (lightSub D δ i rule.querySet ∩ Err).Nonempty}).toReal ≤
        ∑ j ∈ lightCoords D δ i ∩ Err, queryProb D i j := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      have hprob (j : Fin n) : queryProb D i j =
          ∑ rule : NonadaptiveRule n Γ (Option Γ) q,
            ((D i) rule).toReal * if j ∈ rule.querySet then (1 : ℝ) else 0 := by
        simpa [queryProb_eq_toOuterMeasure] using
          Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite (D i) {rule | j ∈ rule.querySet}
      simp_rw [hprob]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun rule _ ↦ ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      simp only [Set.mem_ofPred_eq]
      split_ifs with hne
      · rcases hne with ⟨j, hj⟩
        rw [lightSub_eq_inter] at hj
        have hj1 : j ∈ rule.querySet :=
          (Finset.mem_inter.mp (Finset.mem_inter.mp hj).1).1
        have hj2 : j ∈ lightCoords D δ i ∩ Err :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hj).1).2,
            (Finset.mem_inter.mp hj).2⟩
        calc
          (1 : ℝ) = if j ∈ rule.querySet then (1 : ℝ) else 0 := by simp only [hj1, ↓reduceIte]
          _ ≤ ∑ j' ∈ lightCoords D δ i ∩ Err, if j' ∈ rule.querySet then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun j' ↦ if j' ∈ rule.querySet then (1 : ℝ) else 0)
              (fun _ _ ↦ by positivity) hj2
      · exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hlight_bound :
        ∑ j ∈ lightCoords D δ i ∩ Err, queryProb D i j ≤
        ((lightCoords D δ i ∩ Err).card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) := by
      calc
        ∑ j ∈ lightCoords D δ i ∩ Err, queryProb D i j
            ≤ ∑ _j ∈ lightCoords D δ i ∩ Err, (q : ℝ) / (δ * (n : ℝ)) :=
              Finset.sum_le_sum fun j hj ↦
                (mem_lightCoords_iff D δ i j).mp (Finset.mem_inter.mp hj).1
        _ = ((lightCoords D δ i ∩ Err).card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((lightCoords D δ i ∩ Err).card : ℝ) ≤ (Err.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hqdn : 0 ≤ (q : ℝ) / (δ * (n : ℝ)) := by positivity
    calc
      ((D i).toOuterMeasure
        {rule | (lightSub D δ i rule.querySet ∩ Err).Nonempty}).toReal
          ≤ ((lightCoords D δ i ∩ Err).card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) :=
            hmarkov.trans hlight_bound
      _ ≤ (Err.card : ℝ) * ((q : ℝ) / (δ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le hqdn
      _ ≤ (r * (n : ℝ)) * ((q : ℝ) / (δ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hErr hqdn
      _ = r * (q : ℝ) / δ := by field_simp [hnR.ne', hδ.ne']

/-! ### Exact nonadaptive RLDC-to-LDC and RLCC-to-LCC reductions -/

private theorem derivedRule_eval_clean
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)}
    {L : Finset (Fin n)} {i : Fin m} {b : Fin k → Γ} {y : Fin n → Γ}
    {rule : NonadaptiveRule n Γ (Option Γ) q}
    (hclean : ∀ j ∈ rule.querySet ∩ L, y j = C b j)
    (hcomp : rule.eval (C b) = some (target b i)) (u : Γ) :
    (¬ IsRuleNonsmoothable C target L i b rule → (derivedRule L rule u).eval y = target b i) ∧
    (IsRuleNonsmoothable C target L i b rule → (derivedRule L rule u).eval y = u) := by
  classical
  constructor
  · intro hnotns
    have hgood : IsGoodLightPattern L rule (fun j _ ↦ y j) (target b i) := by
      rw [isGoodLightPattern_iff]
      constructor
      · refine ⟨fun j ↦ C b j.val, fun j hj ↦ (hclean j hj).symm, ?_⟩
        rwa [← NonadaptiveRule.eval_eq_table]
      · intro z hz
        cases htab : rule.table z with
        | none => exact Or.inr rfl
        | some σ =>
          by_cases hσ : σ = target b i
          · exact Or.inl (by rw [hσ])
          · exfalso
            apply hnotns
            rw [isRuleNonsmoothable_iff]
            refine ⟨z, fun j hjL ↦ ?_, σ, hσ, htab⟩
            have hjinter : j.val ∈ rule.querySet ∩ L := Finset.mem_inter.mpr ⟨j.property, hjL⟩
            exact (hz j.val hjinter).trans (hclean j.val hjinter)
    exact derivedRule_eval_of_isGoodLightPattern hgood u
  · intro hns
    have hnotgood : ¬ ∃ σ : Γ, IsGoodLightPattern L rule (fun j _ ↦ y j) σ := by
      rintro ⟨σ, hgood⟩
      have hall := (isGoodLightPattern_iff.mp hgood).2
      rcases isRuleNonsmoothable_iff.mp hns with ⟨z', hz', τ, hτne, htab'⟩
      have h1 := hall (fun j ↦ C b j.val) (fun j hj ↦ (hclean j hj).symm)
      have h2 := hall z' fun j hj ↦ (hz' ⟨j, (Finset.mem_inter.mp hj).1⟩
        (Finset.mem_inter.mp hj).2).trans (hclean j hj).symm
      rw [← NonadaptiveRule.eval_eq_table, hcomp] at h1
      rw [htab'] at h2
      have hσ1 : target b i = σ := by
        rcases h1 with h | h
        · exact Option.some.inj h
        · cases h
      have hσ2 : τ = σ := by
        rcases h2 with h | h
        · exact Option.some.inj h
        · cases h
      exact hτne (hσ2.trans hσ1.symm)
    exact derivedRule_eval_of_not_exists_isGoodLightPattern hnotgood u

/-- **Master nonadaptive RLDC/RLCC-to-LDC/LCC reduction**: every nonadaptive `(q, δ, 1 - ε, s)`
relaxed target decoder yields a nonadaptive `(q, r, ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ)`
local target decoder for every decoding radius `r ≥ 0`. -/
theorem nonadaptive_relaxed_to_local_imperfect [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ ε s r : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ (1 - ε) s D)
    (hδ : 0 < δ) (hr : 0 ≤ r) :
    ∃ D' : NonadaptiveLocalDecoder n m Γ q,
      IsNonadaptiveLocalTargetDecoder C target r
        (ε + s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) +
          r * (q : ℝ) / δ) D' := by
  classical
  let D' : NonadaptiveLocalDecoder n m Γ q := fun i ↦
    (D i).bind fun rule ↦
      (Cslib.Probability.PMF.uniformOfFintype Γ).map (derivedRule (lightCoords D δ i) rule)
  refine ⟨D', isNonadaptiveLocalTargetDecoder_iff.mpr fun b i y hy ↦ ?_⟩
  set L := lightCoords D δ i
  let Err : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ y j ≠ C b j
  have hErr : (Err.card : ℝ) ≤ r * (n : ℝ) := hy
  have hexpand :
      ((evalNonadaptiveLocalDecoder D' y i).toOuterMeasure {σ | σ ≠ target b i}).toReal =
      ∑ rule : NonadaptiveRule n Γ (Option Γ) q, ((D i) rule).toReal *
        (((Cslib.Probability.PMF.uniformOfFintype Γ).map
          fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure {σ | σ ≠ target b i}).toReal := by
    have hmap : evalNonadaptiveLocalDecoder D' y i =
        (D i).bind fun rule ↦
          (Cslib.Probability.PMF.uniformOfFintype Γ).map fun u ↦ (derivedRule L rule u).eval y := by
      simp only [evalNonadaptiveLocalDecoder_eq_map, D', PMF.map_bind, PMF.map_comp,
        Function.comp_def, L]
    rw [hmap, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun rule _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [hexpand]
  have hpoint (rule : NonadaptiveRule n Γ (Option Γ) q) :
      (((Cslib.Probability.PMF.uniformOfFintype Γ).map
        fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤
      (1 - 1 / (Fintype.card Γ : ℝ)) *
        (if IsRuleNonsmoothable C target L i b rule then (1 : ℝ) else 0) +
      (if (lightSub D δ i rule.querySet ∩ Err).Nonempty then (1 : ℝ) else 0) +
      (if rule.eval (C b) ≠ some (target b i) then (1 : ℝ) else 0) := by
    have h1sub_nn : 0 ≤ 1 - 1 / (Fintype.card Γ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card Γ : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
      rw [sub_nonneg, div_le_one (by linarith)]
      exact h1
    by_cases hcor : (lightSub D δ i rule.querySet ∩ Err).Nonempty
    · simp only [hcor, ↓reduceIte]
      have hle1 : (((Cslib.Probability.PMF.uniformOfFintype Γ).map
          fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure
            {σ | σ ≠ target b i}).toReal ≤ 1 := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      have hnn1 : 0 ≤ (1 - 1 / (Fintype.card Γ : ℝ)) *
          (if IsRuleNonsmoothable C target L i b rule then (1 : ℝ) else 0) := by positivity
      have hnn2 : 0 ≤ (if rule.eval (C b) ≠ some (target b i) then (1 : ℝ) else 0) := by positivity
      linarith
    · by_cases hbadc : rule.eval (C b) ≠ some (target b i)
      · have hite : (if rule.eval (C b) ≠ some (target b i) then (1 : ℝ) else 0) = 1 := by
          simp [hbadc]
        simp only [hcor, hite, ↓reduceIte]
        have hle1 : (((Cslib.Probability.PMF.uniformOfFintype Γ).map
            fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure
              {σ | σ ≠ target b i}).toReal ≤ 1 := by
          simpa only [ENNReal.toReal_one] using
            ENNReal.toReal_mono ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
        have hnn1 : 0 ≤ (1 - 1 / (Fintype.card Γ : ℝ)) *
            (if IsRuleNonsmoothable C target L i b rule then (1 : ℝ) else 0) := by positivity
        linarith
      · simp only [hcor, hbadc, ↓reduceIte, add_zero]
        have hcomp : rule.eval (C b) = some (target b i) := by
          push Not at hbadc; exact hbadc
        have hclean : ∀ j ∈ rule.querySet ∩ L, y j = C b j := by
          intro j hj
          by_contra hne
          rw [lightSub_eq_inter] at hcor
          exact hcor ⟨j, Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩⟩
        by_cases hns : IsRuleNonsmoothable C target L i b rule
        · simp only [hns, ↓reduceIte, mul_one]
          have heq : (Cslib.Probability.PMF.uniformOfFintype Γ).map
              (fun u ↦ (derivedRule L rule u).eval y) =
              Cslib.Probability.PMF.uniformOfFintype Γ := by
            have hfun : (fun u ↦ (derivedRule L rule u).eval y) = id :=
              funext fun u ↦ (derivedRule_eval_clean hclean hcomp u).2 hns
            rw [hfun, PMF.map_id]
          rw [heq, toOuterMeasure_ne_toReal_eq_one_sub,
            Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, one_div]
        · simp only [hns, ↓reduceIte, mul_zero]
          have heq : (Cslib.Probability.PMF.uniformOfFintype Γ).map
              (fun u ↦ (derivedRule L rule u).eval y) = PMF.pure (target b i) := by
            have hfun : (fun u ↦ (derivedRule L rule u).eval y) = Function.const Γ (target b i) :=
              funext fun u ↦ (derivedRule_eval_clean hclean hcomp u).1 hns
            rw [hfun, PMF.map_const]
          rw [heq, toOuterMeasure_ne_toReal_eq_one_sub, PMF.pure_apply_self, ENNReal.toReal_one,
            sub_self]
  have hsum_le :
      ∑ rule : NonadaptiveRule n Γ (Option Γ) q, ((D i) rule).toReal *
        (((Cslib.Probability.PMF.uniformOfFintype Γ).map
          fun u ↦ (derivedRule L rule u).eval y).toOuterMeasure {σ | σ ≠ target b i}).toReal ≤
      (1 - 1 / (Fintype.card Γ : ℝ)) *
        ((D i).toOuterMeasure {rule | IsRuleNonsmoothable C target L i b rule}).toReal +
      ((D i).toOuterMeasure {rule | (lightSub D δ i rule.querySet ∩ Err).Nonempty}).toReal +
      ((D i).toOuterMeasure {rule | rule.eval (C b) ≠ some (target b i)}).toReal := by
    have hsplit :
        ∑ rule : NonadaptiveRule n Γ (Option Γ) q, ((D i) rule).toReal *
          ((1 - 1 / (Fintype.card Γ : ℝ)) *
            (if IsRuleNonsmoothable C target L i b rule then (1 : ℝ) else 0) +
          (if (lightSub D δ i rule.querySet ∩ Err).Nonempty then (1 : ℝ) else 0) +
          (if rule.eval (C b) ≠ some (target b i) then (1 : ℝ) else 0)) =
        (1 - 1 / (Fintype.card Γ : ℝ)) *
          ((D i).toOuterMeasure {rule | IsRuleNonsmoothable C target L i b rule}).toReal +
        ((D i).toOuterMeasure {rule | (lightSub D δ i rule.querySet ∩ Err).Nonempty}).toReal +
        ((D i).toOuterMeasure {rule | rule.eval (C b) ≠ some (target b i)}).toReal := by
      simp_rw [mul_add, Finset.sum_add_distrib,
        Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rule _ ↦ by ring
    rw [← hsplit]
    exact Finset.sum_le_sum fun rule _ ↦
      mul_le_mul_of_nonneg_left (hpoint rule) ENNReal.toReal_nonneg
  have hns_le := rule_nonsmoothable_mass_le hD hδ i b
  have hcor_le := corrupted_light_prob_le D hδ hr i Err hErr
  have hcomp_le :
      ((D i).toOuterMeasure {rule | rule.eval (C b) ≠ some (target b i)}).toReal ≤ ε := by
    have hpre : ({rule : NonadaptiveRule n Γ (Option Γ) q | rule.eval (C b) ≠ some (target b i)} :
        Set _) =
        (fun rule : NonadaptiveRule n Γ (Option Γ) q ↦ rule.eval (C b)) ⁻¹'
          {o | o ≠ some (target b i)} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, ← evalNonadaptiveRelaxedDecoder_eq_map,
      toOuterMeasure_ne_toReal_eq_one_sub]
    have h1 := hD.completeness b i
    linarith
  have h1sub_nn : 0 ≤ 1 - 1 / (Fintype.card Γ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card Γ : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h1
  have hmul_ns := mul_le_mul_of_nonneg_left hns_le h1sub_nn
  linarith

/-- Every nonadaptive `(q, δ, 1, s)`-RLDC over any finite nonempty alphabet `Γ` is a nonadaptive
`(q, r, s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ)`-LDC for every `r ≥ 0`. -/
theorem nonadaptive_rldc_to_ldc [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {δ s r : ℝ}
    (hC : IsNonadaptiveRLDC C q δ 1 s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLDC C q r
      (s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) + r * (q : ℝ) / δ) := by
  rcases isNonadaptiveRLDC_iff.mp hC with ⟨D, hD⟩
  have hD' : IsNonadaptiveRelaxedTargetDecoder C (fun b i ↦ b i) δ (1 - 0) s D := by
    simpa using hD
  obtain ⟨D', hD''⟩ := nonadaptive_relaxed_to_local_imperfect hD' hδ hr
  exact isNonadaptiveLDC_iff.mpr ⟨D', by simpa using hD''⟩

/-- Binary specialization of `nonadaptive_rldc_to_ldc`. -/
theorem nonadaptive_rldc_to_ldc_binary {C : (Fin k → Bool) → (Fin n → Bool)} {δ s r : ℝ}
    (hC : IsNonadaptiveRLDC C q δ 1 s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLDC C q r (s * 2 ^ q / 2 + r * (q : ℝ) / δ) := by
  have h := nonadaptive_rldc_to_ldc hC hδ hr
  have hval : s * (Fintype.card Bool : ℝ) ^ q * (1 - 1 / (Fintype.card Bool : ℝ)) +
      r * (q : ℝ) / δ = s * 2 ^ q / 2 + r * (q : ℝ) / δ := by
    rw [Fintype.card_bool]
    norm_num
    ring
  rwa [hval] at h

/-- Every nonadaptive `(q, δ, 1, s)`-RLCC is a nonadaptive
`(q, r, s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ)`-LCC for every `r ≥ 0`. -/
theorem nonadaptive_rlcc_to_lcc [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {δ s r : ℝ}
    (hC : IsNonadaptiveRLCC C q δ 1 s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLCC C q r
      (s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) + r * (q : ℝ) / δ) := by
  rcases isNonadaptiveRLCC_iff.mp hC with ⟨D, hD⟩
  have hD' : IsNonadaptiveRelaxedTargetDecoder C C δ (1 - 0) s D := by simpa using hD
  obtain ⟨D', hD''⟩ := nonadaptive_relaxed_to_local_imperfect hD' hδ hr
  exact isNonadaptiveLCC_iff.mpr ⟨D', by simpa using hD''⟩

/-- Imperfect-completeness reduction: every nonadaptive `(q, δ, 1 - ε, s)`-RLDC is a nonadaptive
`(q, r, ε + s * |Γ| ^ q * (1 - 1 / |Γ|) + r * q / δ)`-LDC. -/
theorem rldc_to_ldc_imperfect [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {δ ε s r : ℝ}
    (hC : IsNonadaptiveRLDC C q δ (1 - ε) s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLDC C q r
      (ε + s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) + r * (q : ℝ) / δ) :=
  let ⟨_, hD⟩ := isNonadaptiveRLDC_iff.mp hC
  isNonadaptiveLDC_iff.mpr (nonadaptive_relaxed_to_local_imperfect hD hδ hr)

/-- Binary specialization of `rldc_to_ldc_imperfect`. -/
theorem rldc_to_ldc_imperfect_binary {C : (Fin k → Bool) → (Fin n → Bool)} {δ ε s r : ℝ}
    (hC : IsNonadaptiveRLDC C q δ (1 - ε) s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLDC C q r (ε + s * 2 ^ q / 2 + r * (q : ℝ) / δ) := by
  have h := rldc_to_ldc_imperfect hC hδ hr
  have hval : ε + s * (Fintype.card Bool : ℝ) ^ q * (1 - 1 / (Fintype.card Bool : ℝ)) +
      r * (q : ℝ) / δ = ε + s * 2 ^ q / 2 + r * (q : ℝ) / δ := by
    rw [Fintype.card_bool]
    norm_num
    ring
  rwa [hval] at h

/-- Imperfect-completeness reduction for nonadaptive RLCCs. -/
theorem rlcc_to_lcc_imperfect [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {δ ε s r : ℝ}
    (hC : IsNonadaptiveRLCC C q δ (1 - ε) s) (hδ : 0 < δ) (hr : 0 ≤ r) :
    IsNonadaptiveLCC C q r
      (ε + s * (Fintype.card Γ : ℝ) ^ q * (1 - 1 / (Fintype.card Γ : ℝ)) + r * (q : ℝ) / δ) :=
  let ⟨_, hD⟩ := isNonadaptiveRLCC_iff.mp hC
  isNonadaptiveLCC_iff.mpr (nonadaptive_relaxed_to_local_imperfect hD hδ hr)

/-! ### Unanimous soundness amplification for perfect-completeness relaxed decoders -/

/-- Unanimous agreement combiner for `t` independent relaxed decoder outputs: outputs `some σ`
iff all `t` invocations output `some σ`, else `none`. -/
def unanimousVote [DecidableEq Γ] {t : ℕ} (ht : 0 < t) (outs : Fin t → Option Γ) : Option Γ :=
  if ∀ ℓ : Fin t, outs ℓ = outs ⟨0, ht⟩ then outs ⟨0, ht⟩ else none

private theorem pi_toOuterMeasure_pi_toReal_aux {t : ℕ} {Ω : Fin t → Type*} [∀ ℓ, Finite (Ω ℓ)]
    (p : ∀ ℓ, PMF (Ω ℓ)) (S : ∀ ℓ, Set (Ω ℓ)) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | ∀ ℓ, ω ℓ ∈ S ℓ}).toReal =
      ∏ ℓ : Fin t, ((p ℓ).toOuterMeasure (S ℓ)).toReal := by
  classical
  let (ℓ : Fin t) : Fintype (Ω ℓ) := Fintype.ofFinite (Ω ℓ)
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  congr 1
  simp only [Set.mem_ofPred_eq]
  by_cases hall : ∀ ℓ, ω ℓ ∈ S ℓ
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨ℓ₀, hℓ₀⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp only [hℓ₀, ↓reduceIte])).symm

/-- Unanimous `t`-fold repetition amplifies perfect-completeness nonadaptive relaxed soundness
from `s` to `s ^ t`. -/
theorem nonadaptive_relaxed_target_amplification [Finite Γ] [DecidableEq Γ]
    {C : (Fin k → Γ) → (Fin n → Γ)} {target : (Fin k → Γ) → (Fin m → Γ)} {δ s : ℝ}
    {D : NonadaptiveRelaxedLocalDecoder n m Γ q}
    (hD : IsNonadaptiveRelaxedTargetDecoder C target δ 1 s D)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ D' : NonadaptiveRelaxedLocalDecoder n m Γ (t * q),
      IsNonadaptiveRelaxedTargetDecoder C target δ 1 (s ^ t) D' := by
  classical
  let := Fintype.ofFinite Γ
  have ht0 : 0 < t := ht
  let D' : NonadaptiveRelaxedLocalDecoder n m Γ (t * q) := fun i ↦
    (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).map fun rs ↦
      (NonadaptiveRule.tuple rs).map (unanimousVote ht0)
  refine ⟨D', ?_, ?_⟩
  · intro b i
    have hmap : evalNonadaptiveRelaxedDecoder D' (C b) i = PMF.pure (some (target b i)) := by
      have hsupp : ∀ rs ∈ (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).support,
          unanimousVote ht0 (fun ℓ ↦ (rs ℓ).eval (C b)) = some (target b i) := by
        intro rs hrs
        have hall : ∀ ℓ : Fin t, (rs ℓ).eval (C b) = some (target b i) := fun ℓ ↦
          eval_eq_some_of_perfect_completeness hD
            ((Cslib.Probability.PMF.mem_support_pi_iff _ rs).mp hrs ℓ) b
        simp [unanimousVote, hall]
      ext o
      rw [evalNonadaptiveRelaxedDecoder_eq_map]
      dsimp only [D']
      rw [PMF.map_comp, PMF.map_apply, PMF.pure_apply]
      by_cases ho : o = some (target b i)
      · subst ho
        simp only [↓reduceIte]
        rw [← PMF.tsum_coe (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i)]
        refine tsum_congr fun rs ↦ ?_
        by_cases hrs : rs ∈ (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).support
        · simp [NonadaptiveRule.eval_map, NonadaptiveRule.eval_tuple, hsupp rs hrs]
        · simp [((Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).apply_eq_zero_iff rs).mpr hrs]
      · simp only [ho, ↓reduceIte]
        refine tsum_eq_zero_iff.mpr fun rs ↦ ?_
        by_cases hrs : rs ∈ (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).support
        · simp [NonadaptiveRule.eval_map, NonadaptiveRule.eval_tuple, hsupp rs hrs, ho]
        · simp [((Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).apply_eq_zero_iff rs).mpr hrs]
    rw [hmap]
    simp
  · intro b i y hy
    let Bad : Set (NonadaptiveRule n Γ (Option Γ) q) :=
      {r | r.eval y ≠ some (target b i) ∧ r.eval y ≠ none}
    have hbad_le : ((D i).toOuterMeasure Bad).toReal ≤ s := by
      have hpre : Bad = (fun r : NonadaptiveRule n Γ (Option Γ) q ↦ r.eval y) ⁻¹'
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} := rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, ← evalNonadaptiveRelaxedDecoder_eq_map]
      exact hD.soundness b i y hy
    have hsub :
        (evalNonadaptiveRelaxedDecoder D' y i).toOuterMeasure
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none} ≤
        (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).toOuterMeasure
          {rs | ∀ ℓ, rs ℓ ∈ Bad} := by
      simp only [evalNonadaptiveRelaxedDecoder_eq_map, D', PMF.map_comp,
        PMF.toOuterMeasure_map_apply]
      refine (Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).toOuterMeasure.mono ?_
      intro rs hrs
      simp only [Set.mem_preimage, Function.comp_def, NonadaptiveRule.eval_map,
        NonadaptiveRule.eval_tuple, Set.mem_ofPred_eq, unanimousVote] at hrs
      by_cases hall : ∀ ℓ : Fin t, (rs ℓ).eval y = (rs ⟨0, ht0⟩).eval y
      · simp only [hall, implies_true, ↓reduceIte] at hrs
        intro ℓ
        simpa only [Bad, Set.mem_ofPred_eq, hall ℓ] using hrs
      · simp only [hall, ↓reduceIte] at hrs
        exact absurd rfl hrs.2
    calc
      ((evalNonadaptiveRelaxedDecoder D' y i).toOuterMeasure
          {o : Option Γ | o ≠ some (target b i) ∧ o ≠ none}).toReal
          ≤ ((Cslib.Probability.PMF.pi fun _ : Fin t ↦ D i).toOuterMeasure
              {rs | ∀ ℓ, rs ℓ ∈ Bad}).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
      _ = ∏ _ℓ : Fin t, ((D i).toOuterMeasure Bad).toReal :=
            pi_toOuterMeasure_pi_toReal_aux (fun _ : Fin t ↦ D i) (fun _ ↦ Bad)
      _ ≤ ∏ _ℓ : Fin t, s :=
            Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun _ _ ↦ hbad_le
      _ = s ^ t := by simp

/-- Soundness amplification for perfect-completeness nonadaptive RLDCs. -/
theorem nonadaptive_rldc_amplification [Finite Γ] [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)}
    {δ s : ℝ} (hC : IsNonadaptiveRLDC C q δ 1 s) {t : ℕ} (ht : 1 ≤ t) :
    IsNonadaptiveRLDC C (t * q) δ 1 (s ^ t) :=
  let ⟨_, hD⟩ := isNonadaptiveRLDC_iff.mp hC
  isNonadaptiveRLDC_iff.mpr (nonadaptive_relaxed_target_amplification hD ht)

/-- Soundness amplification for perfect-completeness nonadaptive RLCCs. -/
theorem nonadaptive_rlcc_amplification [Finite Γ] [DecidableEq Γ] {C : (Fin k → Γ) → (Fin n → Γ)}
    {δ s : ℝ} (hC : IsNonadaptiveRLCC C q δ 1 s) {t : ℕ} (ht : 1 ≤ t) :
    IsNonadaptiveRLCC C (t * q) δ 1 (s ^ t) :=
  let ⟨_, hD⟩ := isNonadaptiveRLCC_iff.mp hC
  isNonadaptiveRLCC_iff.mpr (nonadaptive_relaxed_target_amplification hD ht)

end LocalCodes

end Cslib.LocallyDecodable
