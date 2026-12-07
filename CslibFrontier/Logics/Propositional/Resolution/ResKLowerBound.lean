/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Resolution.BoundaryExpansion
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.ResK
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Logics.Propositional.Resolution.Restrict
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segerlind–Buss–Impagliazzo lower bounds for k-DNF resolution

This module formalizes Segerlind, Buss, and Impagliazzo's exponential lower bounds for general
(DAG-like) `Res(k)` refutations of constant-width CNFs [SegerlindBussImpagliazzo2004], building
on Krajíček's `Res(k)` system [Krajicek2001] and complementing the tree-like weak-PHP lower bound
of Esteban, Galesi, and Messner [EstebanGalesiMessner2004] in
`CslibFrontier.Logics.Propositional.Resolution.ResK`:

1. **Covering-number switching lemma for small restrictions** (`sbiSwitching_prob_le`):
   Over the finite product space `ω : V → Fin (2 * M)` representing independent partial assignments
   fixing each variable to `true` or `false` with probability `1 / (2 * M)` each and leaving it
   free with probability `1 - 1 / M`, every `k`-DNF `F` simplifies under `decodeRestrict M ω` to a
   function computed by a `DecisionTree` of depth at most `sbiHeight M k b` except on a fraction at
   most `(1 / 2 : ℝ) ^ b` of outcomes. The proof proceeds by induction on `k` via the greedy
   disjoint-packing vs. small-cover dichotomy (`exists_disjoint_or_cover`).
2. **Existence of unsatisfiable expanding `w`-CNFs surviving small restrictions**
   (`exists_unsat_expanding_wcnf`, `restrictProb_clause_damaged_le`,
   `not_refutableInWidth_restrictBy_of_goodRestrict`):
   Finite counting over `Fin m → WClause n w` produces an unsatisfiable `w`-CNF on `Fin n` with
   `2 ^ w * n` clauses whose variable expansion survives random small restrictions
   `decodeRestrict M ω` with probability `> 1 / 2`, preserving linear resolution width via
   `CNF.width_lower_of_isBoundaryExpander` [BenSassonWigderson2001] from `BoundaryExpansion`.
3. **General (DAG-like) `Res(k)` exponential lower bound**
   (`sbi_resK_size_lower_bound_of_expanding`, `exists_unsat_wcnf_resK_size_ge`,
   `exists_unsat_wcnf_resK_superpolynomial`):
   Combining (1)–(2) with the decision-tree-to-narrow-resolution bottleneck
   (`ResK.exists_refutableInWidth_restrictBy_of_decisionTree`) establishes the existential
   constant-`k` `w`-CNF consequence [Segerlind, Buss, and Impagliazzo, Section 7 and
   Theorem 1.2][SegerlindBussImpagliazzo2004]: for every fixed `k ≥ 1`, there is a constant width
   `w = 16 * k * (k + 1)` such that for all sufficiently large `n`, there exists an unsatisfiable
   `w`-CNF on `Fin n` with `2 ^ w * n` clauses whose every general (DAG-like) `Res(k)` refutation
   has size at least `2 ^ (n ^ (1 / (4 * k * (k + 1))) / 2)`. (High-probability `1 - o(1)` random
   `w`-CNF lower bounds, weak `2-PHP^{2n}_n` bounds up to `k ≤ √(log n / log log n)`, and the
   `Res(k)` vs. `Res(k + 1)` depth hierarchy are outside the scope of this module.)

## Main definitions

* `Cslib.Logic.PL.SBI.decodeCoord`, `Cslib.Logic.PL.SBI.decodeRestrict`: finite probability space
  for independent `1 / M` random restrictions.
* `Cslib.Logic.PL.SBI.sbiCover`, `Cslib.Logic.PL.SBI.sbiHeight`: cover thresholds and decision-tree
  depth bounds in the covering-number switching lemma.
* `Cslib.Logic.PL.SBI.WClause`, `Cslib.Logic.PL.SBI.toCNF`: `w`-clauses with distinct variables.

## Main results

* `Cslib.Logic.PL.SBI.sbiSwitching_prob_le`: Segerlind–Buss–Impagliazzo covering-number switching
  lemma for small restrictions.
* `Cslib.Logic.PL.SBI.exists_unsat_expanding_wcnf`: existence of unsatisfiable expanding `w`-CNFs
  with `2 ^ w * n` clauses.
* `Cslib.Logic.PL.SBI.not_refutableInWidth_restrictBy_of_goodRestrict`: small restrictions leaving
  at least `3 * w / 4` literals per clause preserve linear resolution width.
* `Cslib.Logic.PL.SBI.sbi_resK_size_lower_bound_of_expanding`: parametric general `Res(k)` size
  lower bound on expanding `w`-CNFs.
* `Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_size_ge`: exponential
  `2 ^ (n ^ (1 / (4 * k * (k + 1))) / 2)` lower bound for general (DAG-like) `Res(k)`.
* `Cslib.Logic.PL.SBI.exists_unsat_wcnf_resK_superpolynomial`: superpolynomial lower bound for
  general `Res(k)` against arbitrary polynomial degree `d`.

## References

* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001]
* [J. L. Esteban, N. Galesi, J. Messner, *On the complexity of resolution with bounded
  conjunctions*, Section 4][EstebanGalesiMessner2004]
* [J. Krajíček, *On the weak pigeonhole principle*][Krajicek2001]
* [N. Segerlind, S. Buss, R. Impagliazzo, *A switching lemma for small restrictions and lower
  bounds for k-DNF resolution*, Theorem 1.2, Section 3, and Section 7][SegerlindBussImpagliazzo2004]
-/

public section

namespace Cslib.Logic.PL

namespace SBI

open Cslib.BitString Finset
open CNF (clauseVars configVars uniqueBoundary)

/-! ### Section 1: Finite probability space and independence for small restrictions -/

/-- Decode a coordinate sample in `Fin (2 * M)` into a partial truth value: `0 ↦ some true`,
`1 ↦ some false`, and all remaining `2 * M - 2` values map to `none` (free). -/
@[expose] def decodeCoord (M : ℕ) (a : Fin (2 * M)) : Option Bool :=
  if a.val = 0 then some true
  else if a.val = 1 then some false
  else none

/-- Decode a sample `ω : V → Fin (2 * M)` into a partial assignment of `V`. -/
@[expose] def decodeRestrict {V : Type*} (M : ℕ) (ω : V → Fin (2 * M)) :
    PartialAssignment V :=
  fun v => decodeCoord M (ω v)

/-- Uniform probability over a finite product space `V → α`. -/
@[expose] noncomputable def prodProb {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (P : (V → α) → Prop) : ℝ :=
  ((@Finset.filter _ P (Classical.decPred P) Finset.univ).card : ℝ) /
    ((Fintype.card α : ℝ) ^ Fintype.card V)

/-- Uniform probability over the finite space `V → Fin (2 * M)`. -/
@[expose] noncomputable def restrictProb {V : Type*} [Fintype V] [DecidableEq V] (M : ℕ)
    (P : (V → Fin (2 * M)) → Prop) : ℝ :=
  prodProb P

theorem prodProb_eq_div {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (P : (V → α) → Prop) [d : DecidablePred P] :
    prodProb P = ((@Finset.filter _ P d Finset.univ).card : ℝ) /
      ((Fintype.card α : ℝ) ^ Fintype.card V) := by
  simp only [prodProb]
  congr 3
  ext ω
  simp

private lemma restrictProb_eq_div {V : Type*} [Fintype V] [DecidableEq V] (M : ℕ)
    (P : (V → Fin (2 * M)) → Prop) [d : DecidablePred P] :
    restrictProb M P = ((@Finset.filter _ P d Finset.univ).card : ℝ) /
      ((2 * M : ℝ) ^ Fintype.card V) := by
  simpa [restrictProb, Fintype.card_fin] using prodProb_eq_div P

private lemma card_decodeCoord_eq_some {M : ℕ} (hM : 1 ≤ M) (b : Bool) :
    (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some b).card = 1 := by
  have h0 : 0 < 2 * M := by omega
  have h1 : 1 < 2 * M := by omega
  cases b
  · have hset : (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some false) =
        {⟨1, h1⟩} := by
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, decodeCoord, Fin.ext_iff]
      split_ifs <;> simp_all
    rw [hset, card_singleton]
  · have hset : (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a = some true) =
        {⟨0, h0⟩} := by
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, decodeCoord, Fin.ext_iff]
      split_ifs <;> simp_all
    rw [hset, card_singleton]

private lemma card_decodeCoord_ne_none {M : ℕ} (hM : 1 ≤ M) :
    (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a ≠ none).card = 2 := by
  have h0 : 0 < 2 * M := by omega
  have h1 : 1 < 2 * M := by omega
  have hset : (Finset.univ.filter fun a : Fin (2 * M) => decodeCoord M a ≠ none) =
      {⟨0, h0⟩, ⟨1, h1⟩} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, decodeCoord, Fin.ext_iff]
    split_ifs <;> simp_all
  rw [hset, card_pair]
  simp [Fin.ext_iff]

/-- Equivalence splitting `V → α` along a finset `S : Finset V` and its complement `Sᶜ`. -/
private def piSplitFinset {V α : Type*} [DecidableEq V] (S : Finset V) :
    (V → α) ≃ ((v : {x // x ∈ S}) → α) × ((v : {x // x ∉ S}) → α) where
  toFun f := (fun v => f v.val, fun v => f v.val)
  invFun p v := if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
  left_inv f := by
    funext v
    by_cases hv : v ∈ S <;> simp [hv]
  right_inv p := by
    ext ⟨v, hv⟩ <;> simp [hv]

private lemma card_filter_and_of_disjoint {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    [Nonempty α] {S T : Finset V} (hST : Disjoint S T)
    {P Q : (V → α) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∀ ω₁ ω₂, (∀ v ∈ S, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ v ∈ T, ω₁ v = ω₂ v) → (Q ω₁ ↔ Q ω₂)) :
    (Finset.univ.filter fun ω => P ω ∧ Q ω).card * (Fintype.card α) ^ Fintype.card V =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card := by
  classical
  let e := piSplitFinset (α := α) S
  let z : α := Classical.arbitrary α
  let P1 : ({x // x ∈ S} → α) → Prop := fun a => P (e.symm (a, fun _ => z))
  let Q2 : ({x // x ∉ S} → α) → Prop := fun b => Q (e.symm (fun _ => z, b))
  have hPeq : ∀ ω, P ω ↔ P1 (e ω).1 := by
    intro ω
    apply hP
    intro v hv
    simp [e, piSplitFinset, hv]
  have hQeq : ∀ ω, Q ω ↔ Q2 (e ω).2 := by
    intro ω
    apply hQ
    intro v hv
    have hvS : v ∉ S := Finset.disjoint_right.mp hST hv
    simp [e, piSplitFinset, hvS]
  let A := Finset.univ.filter P1
  let B := Finset.univ.filter Q2
  have hPQ : (Finset.univ.filter fun ω => P ω ∧ Q ω).card = A.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      simp only [A, B, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨(hPeq ω).mp hω.1, (hQeq ω).mp hω.2⟩
    · intro ω₁ _ ω₂ _ h
      exact e.injective h
    · intro p hp
      simp only [A, B, mem_product, mem_filter, mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨(hPeq _).mpr (by simpa using hp.1), (hQeq _).mpr (by simpa using hp.2)⟩
  have hPcard : (Finset.univ.filter P).card = A.card * (Fintype.card α) ^ (Sᶜ : Finset V).card := by
    have hBtot : (Finset.univ : Finset ({x // x ∉ S} → α)).card =
        (Fintype.card α) ^ (Sᶜ : Finset V).card := by
      rw [Finset.card_univ, Fintype.card_fun]
      congr 1
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    rw [← hBtot, ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      simp only [A, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact (hPeq ω).mp hω
    · intro ω₁ _ ω₂ _ h
      exact e.injective h
    · intro p hp
      simp only [A, mem_product, mem_filter, mem_univ, true_and, and_true] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_filter, mem_univ, true_and]
      exact (hPeq _).mpr (by simpa using hp)
  have hQcard : (Finset.univ.filter Q).card = (Fintype.card α) ^ S.card * B.card := by
    have hAtot : (Finset.univ : Finset ({x // x ∈ S} → α)).card =
        (Fintype.card α) ^ S.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    rw [← hAtot, ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      simp only [B, mem_product, mem_filter, mem_univ, true_and]
      exact (hQeq ω).mp hω
    · intro ω₁ _ ω₂ _ h
      exact e.injective h
    · intro p hp
      simp only [B, mem_product, mem_filter, mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [mem_filter, mem_univ, true_and]
      exact (hQeq _).mpr (by simpa using hp)
  have hSc : S.card + (Sᶜ : Finset V).card = Fintype.card V := Finset.card_add_card_compl S
  rw [hPQ, hPcard, hQcard, ← hSc, pow_add]
  ring

theorem prodProb_and_of_disjoint {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α]
    {S T : Finset V} (hST : Disjoint S T) {P Q : (V → α) → Prop}
    (hP : ∀ ω₁ ω₂, (∀ v ∈ S, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ v ∈ T, ω₁ v = ω₂ v) → (Q ω₁ ↔ Q ω₂)) :
    prodProb (fun ω => P ω ∧ Q ω) = prodProb P * prodProb Q := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) ^ Fintype.card V := by positivity
  have hcard := card_filter_and_of_disjoint hST hP hQ
  have hcardR : ((Finset.univ.filter fun ω => P ω ∧ Q ω).card : ℝ) *
      ((Fintype.card α : ℝ) ^ Fintype.card V) =
      ((Finset.univ.filter P).card : ℝ) * ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast hcard
  rw [prodProb_eq_div, prodProb_eq_div, prodProb_eq_div, div_mul_div_comm,
    div_eq_div_iff hden.ne' (mul_ne_zero hden.ne' hden.ne')]
  nlinarith

theorem prodProb_mono {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    {P Q : (V → α) → Prop} (hPQ : ∀ ω, P ω → Q ω) : prodProb P ≤ prodProb Q := by
  classical
  rw [prodProb_eq_div, prodProb_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun ω _ => hPQ ω)

theorem prodProb_eq_of_iff {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    {P Q : (V → α) → Prop} (hPQ : ∀ ω, P ω ↔ Q ω) : prodProb P = prodProb Q := by
  classical
  rw [prodProb_eq_div, prodProb_eq_div]
  congr 3
  ext ω
  simp [hPQ]

theorem prodProb_eq_one_of_forall {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    [Nonempty α] {P : (V → α) → Prop} (h : ∀ ω, P ω) : prodProb P = 1 := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) ^ Fintype.card V := by positivity
  rw [prodProb_eq_div]
  have hfilt : (Finset.univ.filter P) = Finset.univ := Finset.filter_true_of_mem fun ω _ => h ω
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, div_self hden.ne']

theorem prodProb_single {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α]
    (v : V) (P : α → Prop) [DecidablePred P] :
    prodProb (fun ω : V → α => P (ω v)) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  have hcard : (Finset.univ.filter fun ω : V → α => P (ω v)).card =
      (Finset.univ.filter P).card * (Fintype.card α) ^ (({v} : Finset V)ᶜ).card := by
    let e := piSplitFinset (α := α) ({v} : Finset V)
    have hcomp : (Finset.univ : Finset ({x // x ∉ ({v} : Finset V)} → α)).card =
        (Fintype.card α) ^ (({v} : Finset V)ᶜ).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_subtype]
      congr 1; congr 1; ext x; simp
    rw [← hcomp, ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => (ω v, (e ω).2)) ?_ ?_ ?_
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      simp [hω]
    · intro ω₁ _ ω₂ _ h
      have hv : ω₁ v = ω₂ v := (Prod.mk.inj h).1
      have hrest : (e ω₁).2 = (e ω₂).2 := (Prod.mk.inj h).2
      funext x
      by_cases hx : x = v
      · subst hx; exact hv
      · have hxn : x ∉ ({v} : Finset V) := by simp [hx]
        exact congrFun hrest ⟨x, hxn⟩
    · intro p hp
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp
      refine ⟨fun x => if hx : x = v then p.1 else p.2 ⟨x, by simp [hx]⟩, ?_, ?_⟩
      · simp [hp]
      · refine Prod.ext (by simp) (funext fun y => ?_)
        have hy : y.val ≠ v := by simpa using y.property
        simp [e, piSplitFinset, hy]
  have hSc : 1 + (({v} : Finset V)ᶜ).card = Fintype.card V := by
    simpa using Finset.card_add_card_compl ({v} : Finset V)
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  rw [prodProb_eq_div, hcard, Nat.cast_mul, Nat.cast_pow, ← hSc, pow_add, pow_one,
    mul_div_mul_right _ _ (by positivity)]

theorem prodProb_exists_le {V α ι : Type*} [Fintype V] [DecidableEq V] [Fintype α] [Fintype ι]
    (P : ι → (V → α) → Prop) : prodProb (fun ω => ∃ a, P a ω) ≤ ∑ a : ι, prodProb (P a) := by
  classical
  simp only [prodProb_eq_div, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter fun ω => ∃ a, P a ω) ⊆
      Finset.univ.biUnion fun a : ι => Finset.univ.filter (P a) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    obtain ⟨a, ha⟩ := hω
    exact ⟨a, ha⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem prodProb_list_exists_le {V α ι : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (L : List ι) (P : ι → (V → α) → Prop) :
    prodProb (fun ω => ∃ a ∈ L, P a ω) ≤ (L.map fun a => prodProb (P a)).sum := by
  classical
  induction L with
  | nil => simp [prodProb]
  | cons a rest ih =>
    have hsplit : prodProb (fun ω => ∃ x ∈ a :: rest, P x ω) ≤
        prodProb (P a) + prodProb (fun ω => ∃ x ∈ rest, P x ω) := by
      rw [prodProb_eq_div, prodProb_eq_div, prodProb_eq_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsub : (Finset.univ.filter fun ω => ∃ x ∈ a :: rest, P x ω) ⊆
          Finset.univ.filter (P a) ∪ Finset.univ.filter (fun ω => ∃ x ∈ rest, P x ω) := by
        intro ω hω
        simp only [mem_filter, mem_univ, true_and, List.mem_cons, mem_union] at hω ⊢
        obtain ⟨x, rfl | hx, hPx⟩ := hω
        · exact Or.inl hPx
        · exact Or.inr ⟨x, hx, hPx⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simpa [List.map_cons, List.sum_cons] using hsplit.trans (add_le_add le_rfl ih)

theorem prodProb_not {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [Nonempty α]
    (P : (V → α) → Prop) : prodProb (fun ω => ¬ P ω) = 1 - prodProb P := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) ^ Fintype.card V := by positivity
  have hsum : (Finset.univ.filter P).card + (Finset.univ.filter fun ω => ¬ P ω).card =
      (Fintype.card α) ^ Fintype.card V := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun]
  have hsumR : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter fun ω => ¬ P ω).card : ℝ) = (Fintype.card α : ℝ) ^ Fintype.card V := by
    exact_mod_cast hsum
  rw [prodProb_eq_div, prodProb_eq_div, eq_sub_iff_add_eq, ← add_div, add_comm, hsumR,
    div_self hden.ne']

private lemma restrictProb_and_of_disjoint {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (hM : 1 ≤ M) {S T : Finset V} (hST : Disjoint S T)
    {P Q : (V → Fin (2 * M)) → Prop}
    (hP : ∀ ω₁ ω₂, (∀ v ∈ S, ω₁ v = ω₂ v) → (P ω₁ ↔ P ω₂))
    (hQ : ∀ ω₁ ω₂, (∀ v ∈ T, ω₁ v = ω₂ v) → (Q ω₁ ↔ Q ω₂)) :
    restrictProb M (fun ω => P ω ∧ Q ω) = restrictProb M P * restrictProb M Q := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  exact prodProb_and_of_disjoint hST hP hQ

private lemma restrictProb_mono {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {P Q : (V → Fin (2 * M)) → Prop} (hPQ : ∀ ω, P ω → Q ω) :
    restrictProb M P ≤ restrictProb M Q :=
  prodProb_mono hPQ

private lemma restrictProb_eq_of_iff {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    {P Q : (V → Fin (2 * M)) → Prop} (hPQ : ∀ ω, P ω ↔ Q ω) :
    restrictProb M P = restrictProb M Q :=
  prodProb_eq_of_iff hPQ

private lemma restrictProb_single {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (hM : 1 ≤ M) (v : V) (P : Fin (2 * M) → Prop) [DecidablePred P] :
    restrictProb M (fun ω : V → Fin (2 * M) => P (ω v)) =
      ((Finset.univ.filter P).card : ℝ) / (2 * M : ℝ) := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  simpa [restrictProb, Fintype.card_fin] using prodProb_single v P

private lemma restrictProb_exists_le {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] {M : ℕ}
    (P : α → (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => ∃ a, P a ω) ≤ ∑ a : α, restrictProb M (P a) :=
  prodProb_exists_le P

private lemma restrictProb_not {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ} (hM : 1 ≤ M)
    (P : (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => ¬ P ω) = 1 - restrictProb M P := by
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  exact prodProb_not P

/-! ### Section 2: SBI Covering-Number Switching Lemma for Small Restrictions -/

/-- A partial assignment fixes every literal of a term `t` to `true`. -/
@[expose] def termSatisfiedBy {V : Type*} (ρ : PartialAssignment V) (t : Term V) : Prop :=
  ∀ l ∈ t, ρ l.1 = some l.2

private instance {V : Type*} (ρ : PartialAssignment V) (t : Term V) :
    Decidable (termSatisfiedBy ρ t) :=
  inferInstanceAs (Decidable (∀ l ∈ t, ρ l.1 = some l.2))

private lemma restrictProb_termSatisfiedBy {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (hM : 1 ≤ M) :
    ∀ (t : Term V), (t.map Prod.fst).Nodup →
      restrictProb M (fun ω => termSatisfiedBy (decodeRestrict M ω) t) =
        (1 / (2 * M : ℝ)) ^ t.length
  | [], _ => by
    classical
    have hden : (0 : ℝ) < (2 * M : ℝ) ^ Fintype.card V := by positivity
    simp only [restrictProb, prodProb, termSatisfiedBy, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      List.length_nil, pow_zero]
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, div_self hden.ne']
  | (v, b) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hv, hnd_rest⟩ := hnd
    have hdisj : Disjoint ({v} : Finset V) (clauseVars rest) := by
      rw [Finset.disjoint_singleton_left, clauseVars, Finset.mem_image]
      rintro ⟨l, hl, rfl⟩
      exact hv (List.mem_map.mpr ⟨l, List.mem_toFinset.mp hl, rfl⟩)
    have hiff : ∀ ω : V → Fin (2 * M),
        termSatisfiedBy (decodeRestrict M ω) ((v, b) :: rest) ↔
          (decodeCoord M (ω v) = some b ∧ termSatisfiedBy (decodeRestrict M ω) rest) := by
      intro ω
      simp [termSatisfiedBy, decodeRestrict]
    rw [restrictProb_eq_of_iff hiff, restrictProb_and_of_disjoint hM hdisj
      (fun ω₁ ω₂ h => by rw [h v (mem_singleton_self v)])
      (fun ω₁ ω₂ h => by
        simp only [termSatisfiedBy, decodeRestrict]
        refine forall₂_congr fun l hl => ?_
        rw [h l.1 (CNF.fst_mem_clauseVars hl)])]
    rw [restrictProb_single hM v (fun a => decodeCoord M a = some b),
      card_decodeCoord_eq_some hM b, Nat.cast_one,
      restrictProb_termSatisfiedBy hM rest hnd_rest, List.length_cons, pow_succ']

private lemma restrictProb_forall_not_termSatisfiedBy {V : Type*} [Fintype V] [DecidableEq V]
    {M k : ℕ} (hM : 1 ≤ M) :
    ∀ (ts : List (Term V)),
      (∀ t ∈ ts, (t.map Prod.fst).Nodup ∧ t.length ≤ k) →
      ts.Pairwise (fun t₁ t₂ => Disjoint (clauseVars t₁) (clauseVars t₂)) →
      restrictProb M (fun ω => ∀ t ∈ ts, ¬ termSatisfiedBy (decodeRestrict M ω) t) ≤
        (1 - (1 / (2 * M : ℝ)) ^ k) ^ ts.length
  | [], _, _ => by
    have hden : (0 : ℝ) < (2 * M : ℝ) ^ Fintype.card V := by positivity
    simp only [restrictProb, prodProb, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, List.length_nil,
      pow_zero]
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, div_self hden.ne']
  | t :: rest, hts, hpw => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hdisj_t, hpw_rest⟩ := hpw
    have ht := hts t (List.mem_cons_self ..)
    have hrest := fun u hu => hts u (List.mem_cons_of_mem t hu)
    let U : Finset V := (rest.flatMap (fun u => u.map Prod.fst)).toFinset
    have hdisj : Disjoint (clauseVars t) U := by
      rw [Finset.disjoint_left]
      intro v hv hvU
      simp only [U, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hvU
      obtain ⟨u, hu, l, hl, rfl⟩ := hvU
      exact Finset.disjoint_left.mp (hdisj_t u hu) hv
        (CNF.fst_mem_clauseVars hl)
    have hiff : ∀ ω : V → Fin (2 * M),
        (∀ u ∈ t :: rest, ¬ termSatisfiedBy (decodeRestrict M ω) u) ↔
          (¬ termSatisfiedBy (decodeRestrict M ω) t ∧
            ∀ u ∈ rest, ¬ termSatisfiedBy (decodeRestrict M ω) u) := by
      intro ω; simp
    rw [restrictProb_eq_of_iff hiff, restrictProb_and_of_disjoint hM hdisj
      (fun ω₁ ω₂ h => by
        simp only [termSatisfiedBy, decodeRestrict]
        refine not_congr (forall₂_congr fun l hl => ?_)
        rw [h l.1 (CNF.fst_mem_clauseVars hl)])
      (fun ω₁ ω₂ h => by
        refine forall₂_congr fun u hu => not_congr ?_
        simp only [termSatisfiedBy, decodeRestrict]
        refine forall₂_congr fun l hl => ?_
        rw [h l.1 (by simp only [U, List.mem_toFinset, List.mem_flatMap, List.mem_map]
                      exact ⟨u, hu, l, hl, rfl⟩)])]
    rw [restrictProb_not hM, restrictProb_termSatisfiedBy hM t ht.1, List.length_cons, pow_succ']
    have h1 : 1 - (1 / (2 * M : ℝ)) ^ t.length ≤ 1 - (1 / (2 * M : ℝ)) ^ k := by
      have hle : (1 / (2 * M : ℝ)) ^ k ≤ (1 / (2 * M : ℝ)) ^ t.length :=
        pow_le_pow_of_le_one (by positivity) (by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * M)) ht.2
      linarith
    have hnn : 0 ≤ 1 - (1 / (2 * M : ℝ)) ^ k := by
      have hle : (1 / (2 * M : ℝ)) ^ k ≤ 1 :=
        pow_le_one₀ (by positivity) (by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * M))
      linarith
    exact mul_le_mul h1 (restrictProb_forall_not_termSatisfiedBy hM rest hrest hpw_rest)
      (by simp only [restrictProb, prodProb]; positivity) hnn

/-- Consistency check: a term contains no variable with both polarities. -/
@[expose] def isConsistent {V : Type*} [DecidableEq V] (t : Term V) : Bool :=
  t.all fun l => decide ((l.1, !l.2) ∉ t)

/-- Normalize a DNF by deduplicating each term and dropping contradictory terms. -/
@[expose] def normalizeDNF {V : Type*} [DecidableEq V] (F : DNF V) : DNF V :=
  (F.map List.dedup).filter isConsistent

theorem normalizeDNF_spec {V : Type*} [DecidableEq V] {k : ℕ} {F : DNF V}
    (hk : DNF.termWidth F ≤ k) :
    (∀ t ∈ normalizeDNF F, (t.map Prod.fst).Nodup ∧ t.length ≤ k) ∧
    (∀ σ, (normalizeDNF F).eval σ = F.eval σ) := by
  have hcons_nd : ∀ {t : Term V}, t.Nodup → isConsistent t = true → (t.map Prod.fst).Nodup := by
    intro t hnd hc
    induction t with
    | nil => simp
    | cons l rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      have hrest_c : isConsistent rest = true := by
        rw [isConsistent, List.all_eq_true] at hc ⊢
        intro x hx
        have := hc x (List.mem_cons_of_mem l hx)
        simp only [decide_eq_true_eq, List.mem_cons, not_or] at this ⊢
        exact this.2
      refine ⟨?_, ih hnd.2 hrest_c⟩
      intro hmem
      obtain ⟨l', hl', heq⟩ := List.mem_map.1 hmem
      have hl_opp : (l.1, !l.2) ∉ l :: rest := by
        rw [isConsistent, List.all_eq_true] at hc
        exact of_decide_eq_true (hc l List.mem_cons_self)
      by_cases hb : l'.2 = l.2
      · have : l' = l := Prod.ext heq hb
        exact hnd.1 (this ▸ hl')
      · have hb' : l'.2 = !l.2 := by cases h1 : l'.2 <;> cases h2 : l.2 <;> simp_all
        have : l' = (l.1, !l.2) := Prod.ext heq hb'
        exact hl_opp (List.mem_cons_of_mem l (this ▸ hl'))
  refine ⟨?_, ?_⟩
  · intro t' ht'
    obtain ⟨hmem_map, hcons⟩ := List.mem_filter.1 ht'
    obtain ⟨t, htF, rfl⟩ := List.mem_map.1 hmem_map
    refine ⟨hcons_nd (List.nodup_dedup t) hcons, ?_⟩
    rw [← List.card_toFinset]
    exact (DNF.termWidth_le_iff.1 hk) t htF
  · intro σ
    rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t', ht', hev'⟩
      obtain ⟨hmem_map, -⟩ := List.mem_filter.1 ht'
      obtain ⟨t, htF, rfl⟩ := List.mem_map.1 hmem_map
      refine ⟨t, htF, (Term.eval_eq_true_iff σ t).2 fun l hl => ?_⟩
      exact (Term.eval_eq_true_iff σ t.dedup).1 hev' l (List.mem_dedup.2 hl)
    · rintro ⟨t, htF, hev⟩
      have hded : Term.eval σ t.dedup = true :=
        (Term.eval_eq_true_iff σ t.dedup).2 fun l hl =>
          (Term.eval_eq_true_iff σ t).1 hev l (List.mem_dedup.1 hl)
      have hcons : isConsistent t.dedup = true := by
        rw [isConsistent, List.all_eq_true]
        intro l hl
        rw [decide_eq_true_eq]
        intro hopp
        have h1 := (Term.eval_eq_true_iff σ t.dedup).1 hded l hl
        have h2 := (Term.eval_eq_true_iff σ t.dedup).1 hded (l.1, !l.2) hopp
        simp only at h2
        rw [h1] at h2
        cases l.2 <;> simp at h2
      exact ⟨t.dedup, List.mem_filter.2 ⟨List.mem_map.2 ⟨t, htF, rfl⟩, hcons⟩, hded⟩

/-- Finset of keys extracted from literals of a term `t` via `key : Literal W → U`. -/
@[expose] def termKeys {W U : Type*} [DecidableEq U] (key : Literal W → U) (t : Term W) :
    Finset U :=
  (t.map key).toFinset

/-- Greedy maximal sublist of terms with pairwise disjoint `termKeys key`. -/
private def greedyDisjointBy {W U : Type*} [DecidableEq U] (key : Literal W → U) :
    DNF W → List (Term W)
  | [] => []
  | t :: rest =>
    let ts := greedyDisjointBy key rest
    if ∀ u ∈ ts, Disjoint (termKeys key t) (termKeys key u) then t :: ts else ts

private lemma greedyDisjointBy_spec {W U : Type*} [DecidableEq U] (key : Literal W → U) :
    ∀ F : DNF W,
      (∀ t ∈ greedyDisjointBy key F, t ∈ F) ∧
      (greedyDisjointBy key F).Pairwise
        (fun t₁ t₂ => Disjoint (termKeys key t₁) (termKeys key t₂)) ∧
      (∀ t ∈ F, t ≠ [] → ∃ u ∈ greedyDisjointBy key F,
        ¬ Disjoint (termKeys key t) (termKeys key u))
  | [] => by simp [greedyDisjointBy]
  | t :: rest => by
    obtain ⟨hsub, hpw, hmax⟩ := greedyDisjointBy_spec key rest
    simp only [greedyDisjointBy]
    split_ifs with h
    · refine ⟨?_, List.pairwise_cons.2 ⟨h, hpw⟩, ?_⟩
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem t (hsub u hu)
      · intro w hw hne
        rcases List.mem_cons.1 hw with rfl | hw
        · refine ⟨w, List.mem_cons_self, ?_⟩
          rw [Finset.not_disjoint_iff]
          cases w with
          | nil => exact absurd rfl hne
          | cons l _ =>
            exact ⟨key l, List.mem_toFinset.2 (List.mem_map.2 ⟨l, List.mem_cons_self, rfl⟩),
              List.mem_toFinset.2 (List.mem_map.2 ⟨l, List.mem_cons_self, rfl⟩)⟩
        · obtain ⟨u, hu, hnd⟩ := hmax w hw hne
          exact ⟨u, List.mem_cons_of_mem t hu, hnd⟩
    · refine ⟨fun u hu => List.mem_cons_of_mem t (hsub u hu), hpw, ?_⟩
      intro w hw hne
      rcases List.mem_cons.1 hw with rfl | hw
      · push Not at h; exact h
      · exact hmax w hw hne

private lemma card_biUnion_termKeys_le {W U : Type*} [DecidableEq U] (key : Literal W → U)
    {k : ℕ} :
    ∀ (ts : List (Term W)), (∀ t ∈ ts, t.length ≤ k) →
      (ts.flatMap (fun t => t.map key)).toFinset.card ≤ k * ts.length
  | [], _ => by simp
  | t :: rest, hk => by
    have h1 : (termKeys key t).card ≤ k :=
      ((List.toFinset_card_le _).trans (List.length_map _).le).trans (hk t List.mem_cons_self)
    have h2 := card_biUnion_termKeys_le key rest fun u hu => hk u (List.mem_cons_of_mem t hu)
    have hsub : ((t :: rest).flatMap (fun u => u.map key)).toFinset ⊆
        termKeys key t ∪ (rest.flatMap (fun u => u.map key)).toFinset := by
      intro v hv
      simp only [List.flatMap_cons, List.mem_toFinset, List.mem_append, mem_union,
        termKeys] at hv ⊢
      exact hv
    calc ((t :: rest).flatMap (fun u => u.map key)).toFinset.card
        ≤ (termKeys key t ∪ (rest.flatMap (fun u => u.map key)).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ (termKeys key t).card + (rest.flatMap (fun u => u.map key)).toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ k + k * rest.length := add_le_add h1 h2
      _ = k * (t :: rest).length := by simp only [List.length_cons]; ring

/-- Greedy key-disjoint packing vs. small key-cover dichotomy for a `k`-DNF without `[]`. -/
theorem exists_disjoint_or_cover_by {W U : Type*} [DecidableEq U] (key : Literal W → U)
    {k : ℕ} {F : DNF W} (hk : ∀ t ∈ F, t.length ≤ k) (hnil : [] ∉ F) (s : ℕ) :
    (∃ ts : List (Term W), (∀ t ∈ ts, t ∈ F) ∧
      ts.Pairwise (fun t₁ t₂ => Disjoint (termKeys key t₁) (termKeys key t₂)) ∧
      s ≤ k * ts.length) ∨
    (∃ S : Finset U, S.card ≤ s ∧ ∀ t ∈ F, ∃ l ∈ t, key l ∈ S) := by
  let ts := greedyDisjointBy key F
  obtain ⟨hsub, hpw, hmax⟩ := greedyDisjointBy_spec key F
  by_cases hs : s ≤ k * ts.length
  · exact Or.inl ⟨ts, hsub, hpw, hs⟩
  · right
    let S : Finset U := (ts.flatMap (fun t => t.map key)).toFinset
    refine ⟨S, (card_biUnion_termKeys_le key ts fun t ht => hk t (hsub t ht)).trans (by omega), ?_⟩
    intro t ht
    have hne : t ≠ [] := fun h => hnil (h ▸ ht)
    obtain ⟨u, hu, hnd⟩ := hmax t ht hne
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hv1, hv2⟩ := hnd
    simp only [termKeys, List.mem_toFinset, List.mem_map] at hv1 hv2
    obtain ⟨l, hl, rfl⟩ := hv1
    obtain ⟨l', hl', heq⟩ := hv2
    refine ⟨l, hl, List.mem_toFinset.2 (List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨l', hl', heq⟩⟩)⟩

private lemma termKeys_fst_eq_clauseVars {V : Type*} [DecidableEq V] (t : Term V) :
    termKeys Prod.fst t = clauseVars t := by
  ext v
  simp [termKeys, clauseVars]

/-- Greedy packing-vs-cover dichotomy for a `k`-DNF without the empty term. -/
private lemma exists_disjoint_or_cover {V : Type*} [DecidableEq V] {k : ℕ} {F : DNF V}
    (hk : ∀ t ∈ F, t.length ≤ k) (hnil : [] ∉ F) (s : ℕ) :
    (∃ ts : List (Term V), (∀ t ∈ ts, t ∈ F) ∧
      ts.Pairwise (fun t₁ t₂ => Disjoint (clauseVars t₁) (clauseVars t₂)) ∧
      s ≤ k * ts.length) ∨
    (∃ S : Finset V, S.card ≤ s ∧ ∀ t ∈ F, ∃ l ∈ t, l.1 ∈ S) := by
  simpa only [termKeys_fst_eq_clauseVars] using exists_disjoint_or_cover_by Prod.fst hk hnil s

/-- Restrict a DNF by an assignment `α : S → Bool` to a finset of variables `S`. -/
private def substFinset {V : Type*} [DecidableEq V] (F : DNF V) (S : Finset V)
    (α : S → Bool) : DNF V :=
  F.filterMap fun t =>
    if ∀ l ∈ t, ∀ h : l.1 ∈ S, α ⟨l.1, h⟩ = l.2 then
      some (t.filter fun l => decide (l.1 ∉ S))
    else
      none

private lemma substFinset_width_le {V : Type*} [DecidableEq V] {k : ℕ} {F : DNF V}
    {S : Finset V} (hk : ∀ t ∈ F, t.length ≤ k + 1)
    (hcov : ∀ t ∈ F, ∃ l ∈ t, l.1 ∈ S) (α : S → Bool) :
    ∀ t' ∈ substFinset F S α, t'.length ≤ k := by
  intro t' ht'
  rw [substFinset, List.mem_filterMap] at ht'
  obtain ⟨t, htF, hspec⟩ := ht'
  split_ifs at hspec with hok
  · cases hspec
    obtain ⟨l, hl, hlS⟩ := hcov t htF
    have hlt : (t.filter fun x => decide (x.1 ∉ S)).length < t.length := by
      have hle := List.length_filter_le (fun x : Literal V => decide (x.1 ∉ S)) t
      have hne : (t.filter fun x => decide (x.1 ∉ S)).length ≠ t.length := by
        intro heq
        have hall := List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist heq)
        have hmem := hall l hl
        simp [hlS] at hmem
      omega
    have htk := hk t htF
    omega

private lemma eval_substFinset {V : Type*} [DecidableEq V] (F : DNF V) (S : Finset V)
    (α : S → Bool) {x : V → Bool} (hx : ∀ v (hv : v ∈ S), x v = α ⟨v, hv⟩) :
    (substFinset F S α).eval x = F.eval x := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', hev'⟩
    rw [substFinset, List.mem_filterMap] at ht'
    obtain ⟨t, htF, hspec⟩ := ht'
    split_ifs at hspec with hok
    · cases hspec
      refine ⟨t, htF, (Term.eval_eq_true_iff x t).mpr fun l hl => ?_⟩
      by_cases hlS : l.1 ∈ S
      · rw [hx l.1 hlS, hok l hl hlS]
      · exact (Term.eval_eq_true_iff x _).mp hev' l (List.mem_filter.mpr ⟨hl, by simp [hlS]⟩)
  · rintro ⟨t, htF, hev⟩
    have hok : ∀ l ∈ t, ∀ h : l.1 ∈ S, α ⟨l.1, h⟩ = l.2 := fun l hl h => by
      rw [← hx l.1 h]
      exact (Term.eval_eq_true_iff x t).mp hev l hl
    refine ⟨t.filter fun l => decide (l.1 ∉ S), ?_, ?_⟩
    · rw [substFinset, List.mem_filterMap]
      exact ⟨t, htF, ite_eq_left_iff.mpr fun h => absurd hok h⟩
    · rw [Term.eval_eq_true_iff]
      intro l hl
      exact (Term.eval_eq_true_iff x t).mp hev l (List.mem_filter.mp hl).1

/-- Build a decision tree querying the free variables of `L` under `ρ`, then branching to the
corresponding leaf tree `leafTree α`. -/
private def queryList {V : Type*} [DecidableEq V] (ρ : PartialAssignment V) :
    List V → ((V → Bool) → DecisionTree V Bool) → (V → Bool) → DecisionTree V Bool
  | [], leafTree, acc => leafTree acc
  | v :: rest, leafTree, acc =>
    match ρ v with
    | some b => queryList ρ rest leafTree (Function.update acc v b)
    | none =>
      DecisionTree.node v
        (queryList ρ rest leafTree (Function.update acc v false))
        (queryList ρ rest leafTree (Function.update acc v true))

private lemma depth_queryList_le {V : Type*} [DecidableEq V] (ρ : PartialAssignment V) (h : ℕ) :
    ∀ (L : List V) (leafTree : (V → Bool) → DecisionTree V Bool) (acc : V → Bool),
      (∀ α, (leafTree α).depth ≤ h) →
      (queryList ρ L leafTree acc).depth ≤ L.length + h
  | [], leafTree, acc, hleaf => by
    simp only [queryList, List.length_nil, zero_add]
    exact hleaf acc
  | v :: rest, leafTree, acc, hleaf => by
    simp only [queryList, List.length_cons]
    cases hρ : ρ v with
    | some b =>
      exact (depth_queryList_le ρ h rest leafTree _ hleaf).trans (by omega)
    | none =>
      simp only [DecisionTree.depth]
      have h0 := depth_queryList_le ρ h rest leafTree (Function.update acc v false) hleaf
      have h1 := depth_queryList_le ρ h rest leafTree (Function.update acc v true) hleaf
      omega

private lemma eval_queryList {V : Type*} [DecidableEq V] (ρ : PartialAssignment V) :
    ∀ (L : List V) (leafTree : (V → Bool) → DecisionTree V Bool)
      (acc x : V → Bool),
      ∃ α : V → Bool,
        (∀ v ∈ L, α v = ρ.fill x v) ∧
        (∀ v ∉ L, α v = acc v) ∧
        (queryList ρ L leafTree acc).eval x = (leafTree α).eval x
  | [], leafTree, acc, x => ⟨acc, by simp, fun _ _ => rfl, rfl⟩
  | v :: rest, leafTree, acc, x => by
    simp only [queryList]
    cases hρ : ρ v with
    | some b =>
      obtain ⟨α, hαL, hαout, hev⟩ :=
        eval_queryList ρ rest leafTree (Function.update acc v b) x
      refine ⟨α, ?_, ?_, hev⟩
      · intro u hu
        rcases List.mem_cons.mp hu with huv | hu
        · subst huv
          by_cases hur : u ∈ rest
          · exact hαL u hur
          · rw [hαout u hur, Function.update_self, PartialAssignment.fill_of_eq_some hρ]
        · exact hαL u hu
      · intro u hu
        have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self ..)
        have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem v h)
        rw [hαout u hur, Function.update_of_ne huv]
    | none =>
      simp only [DecisionTree.eval]
      obtain ⟨α, hαL, hαout, hev⟩ :=
        eval_queryList ρ rest leafTree (Function.update acc v (x v)) x
      refine ⟨α, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with huv | hu
        · subst huv
          by_cases hur : u ∈ rest
          · exact hαL u hur
          · rw [hαout u hur, Function.update_self, PartialAssignment.fill_of_eq_none hρ]
        · exact hαL u hu
      · intro u hu
        have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self ..)
        have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem v h)
        rw [hαout u hur, Function.update_of_ne huv]
      · cases hx : x v <;> simpa [hx] using hev

/-- Cover threshold at level `k` for target failure exponent `b` and restriction parameter `M`. -/
@[expose] def sbiCover (M k b : ℕ) : ℕ :=
  k * b * (2 * M) ^ k

/-- Decision-tree depth bound in the SBI covering-number switching lemma. -/
@[expose] def sbiHeight (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => sbiCover M (k + 1) b + sbiHeight M k (b + sbiCover M (k + 1) b)

private lemma add_sbiHeight_le (M : ℕ) (hM : 1 ≤ M) :
    ∀ k b : ℕ, b + sbiHeight M k b ≤ b * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2)
  | 0, b => by simp [sbiHeight]
  | k + 1, b => by
    simp only [sbiHeight]
    have hrew : b + (sbiCover M (k + 1) b + sbiHeight M k (b + sbiCover M (k + 1) b)) =
        (b + sbiCover M (k + 1) b) + sbiHeight M k (b + sbiCover M (k + 1) b) := by omega
    rw [hrew]
    have ih := add_sbiHeight_le M hM k (b + sbiCover M (k + 1) b)
    have hstep : b + sbiCover M (k + 1) b ≤ b * (k + 2) * (2 * M) ^ (k + 1) := by
      have hpow : 1 ≤ (2 * M) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      simp only [sbiCover]
      nlinarith
    have htri : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
      have hdiv : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      obtain ⟨q, hq⟩ := hdiv
      have h2 : (k + 1) * (k + 2) = 2 * (q + (k + 1)) := by nlinarith
      rw [hq, h2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    calc (b + sbiCover M (k + 1) b) + sbiHeight M k (b + sbiCover M (k + 1) b)
        ≤ (b + sbiCover M (k + 1) b) * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2) := ih
      _ ≤ (b * (k + 2) * (2 * M) ^ (k + 1)) * (k + 2) ^ k * (2 * M) ^ (k * (k + 1) / 2) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul hstep
          exact Nat.pow_le_pow_left (by omega) k
      _ = b * (k + 2) ^ (k + 1) * (2 * M) ^ (k * (k + 1) / 2 + (k + 1)) := by
          rw [pow_succ', pow_add]; ring
      _ = b * (k + 2) ^ (k + 1) * (2 * M) ^ ((k + 1) * (k + 2) / 2) := by rw [htri]

/-- Explicit upper bound on `sbiHeight M k b`. -/
theorem sbiHeight_le {M : ℕ} (hM : 1 ≤ M) (k b : ℕ) :
    sbiHeight M k b ≤ b * (k + 1) ^ k * (2 * M) ^ (k * (k + 1) / 2) :=
  (Nat.le_add_left _ _).trans (add_sbiHeight_le M hM k b)

theorem exp_neg_nat_le_half_pow (b : ℕ) : Real.exp (-(b : ℝ)) ≤ (1 / 2 : ℝ) ^ b := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he
  calc Real.exp (-(b : ℝ)) = Real.exp ((b : ℕ) * (-1 : ℝ)) := by ring_nf
    _ = (Real.exp (-1)) ^ b := Real.exp_natCast_mul b (-1)
    _ ≤ (1 / 2 : ℝ) ^ b := pow_le_pow_left₀ (Real.exp_pos _).le h1 b

/-- Predicate saying `F ↾ ρ` has a decision tree of depth at most `h`. -/
@[expose] def HasShallowTree {V : Type*} (F : DNF V) (ρ : PartialAssignment V) (h : ℕ) : Prop :=
  ∃ T : DecisionTree V Bool, T.depth ≤ h ∧ T.Computes (fun x => F.eval (ρ.fill x))

/-- **Segerlind–Buss–Impagliazzo covering-number switching lemma for small restrictions**
[SegerlindBussImpagliazzo2004, Section 3]: for every `k`-DNF `F` over `V` and every `M ≥ 1`,
`b : ℕ`, the fraction of random restrictions `ω : V → Fin (2 * M)` under which `F ↾ ρ` fails to
have a decision tree of depth at most `sbiHeight M k b` is at most `(1 / 2 : ℝ) ^ b`. -/
theorem sbiSwitching_prob_le {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ} (hM : 1 ≤ M) :
    ∀ (k b : ℕ) (F : DNF V), (∀ t ∈ F, t.length ≤ k) →
      restrictProb M (fun ω => ¬ HasShallowTree F (decodeRestrict M ω) (sbiHeight M k b)) ≤
        (1 / 2 : ℝ) ^ b
  | 0, b, F, hk => by
    classical
    have hgood : ∀ ω : V → Fin (2 * M), HasShallowTree F (decodeRestrict M ω) 0 := by
      intro ω
      by_cases hnil : [] ∈ F
      · refine ⟨DecisionTree.leaf true, le_rfl, fun x => ?_⟩
        symm
        exact (DNF.eval_eq_true_iff _ F).mpr ⟨[], hnil, rfl⟩
      · refine ⟨DecisionTree.leaf false, le_rfl, fun x => ?_⟩
        simp only [DecisionTree.eval_leaf]
        symm
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨t, htF, _⟩ := (DNF.eval_eq_true_iff _ F).mp htrue
        have hlen0 : t.length = 0 := Nat.le_zero.mp (hk t htF)
        exact hnil ((List.length_eq_zero_iff.mp hlen0) ▸ htF)
    have hzero : restrictProb M
        (fun ω => ¬ HasShallowTree F (decodeRestrict M ω) (sbiHeight M 0 b)) = 0 := by
      simp [restrictProb, prodProb, sbiHeight, hgood]
    rw [hzero]
    positivity
  | k + 1, b, F, hk => by
    classical
    let F' := normalizeDNF F
    obtain ⟨hF'spec, hF'eval⟩ := normalizeDNF_spec
      (DNF.termWidth_le_iff.2 fun t ht => (List.toFinset_card_le t).trans (hk t ht))
    have hiff : ∀ ω : V → Fin (2 * M),
        (¬ HasShallowTree F (decodeRestrict M ω) (sbiHeight M (k + 1) b)) ↔
          (¬ HasShallowTree F' (decodeRestrict M ω) (sbiHeight M (k + 1) b)) := by
      intro ω
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨T, hd, hcomp⟩
        exact ⟨T, hd, fun x => (hcomp x).trans (hF'eval _).symm⟩
      · rintro ⟨T, hd, hcomp⟩
        exact ⟨T, hd, fun x => (hcomp x).trans (hF'eval _)⟩
    rw [restrictProb_eq_of_iff hiff]
    by_cases hnil : [] ∈ F'
    · have hgood : ∀ ω, HasShallowTree F' (decodeRestrict M ω) (sbiHeight M (k + 1) b) := by
        intro ω
        refine ⟨DecisionTree.leaf true, Nat.zero_le _, fun x => ?_⟩
        symm
        exact (DNF.eval_eq_true_iff _ F').mpr ⟨[], hnil, rfl⟩
      simp only [restrictProb, prodProb, hgood, not_true_eq_false, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · rcases exists_disjoint_or_cover (fun t ht => (hF'spec t ht).2) hnil
          (sbiCover M (k + 1) b) with ⟨ts, hts_sub, hts_pw, hts_len⟩ | ⟨S, hScard, hScov⟩
      · -- Case 1: Large disjoint packing of (k + 1)-terms.
        have hbad_sub : ∀ ω : V → Fin (2 * M),
            ¬ HasShallowTree F' (decodeRestrict M ω) (sbiHeight M (k + 1) b) →
              ∀ t ∈ ts, ¬ termSatisfiedBy (decodeRestrict M ω) t := by
          intro ω hbad t ht hsat
          apply hbad
          refine ⟨DecisionTree.leaf true, Nat.zero_le _, fun x => ?_⟩
          simp only [DecisionTree.eval_leaf]
          symm
          rw [DNF.eval_eq_true_iff]
          refine ⟨t, hts_sub t ht, (Term.eval_eq_true_iff _ t).mpr fun l hl => ?_⟩
          exact PartialAssignment.fill_of_eq_some (hsat l hl) x
        have h1 := restrictProb_mono hbad_sub
        have h2 := restrictProb_forall_not_termSatisfiedBy hM ts
          (fun t ht => hF'spec t (hts_sub t ht)) hts_pw
        have hm : b * (2 * M) ^ (k + 1) ≤ ts.length := by
          simp only [sbiCover] at hts_len
          have hmul : (k + 1) * (b * (2 * M) ^ (k + 1)) ≤ (k + 1) * ts.length := by
            linarith
          exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
        have hexp1 : (1 - (1 / (2 * M : ℝ)) ^ (k + 1)) ^ ts.length ≤
            Real.exp (-(ts.length : ℝ) * (1 / (2 * M : ℝ)) ^ (k + 1)) := by
          have hbase : 1 - (1 / (2 * M : ℝ)) ^ (k + 1) ≤
              Real.exp (-((1 / (2 * M : ℝ)) ^ (k + 1))) := by
            have := Real.add_one_le_exp (-((1 / (2 * M : ℝ)) ^ (k + 1)))
            linarith
          have hnn : 0 ≤ 1 - (1 / (2 * M : ℝ)) ^ (k + 1) := by
            have hle : (1 / (2 * M : ℝ)) ^ (k + 1) ≤ 1 :=
              pow_le_one₀ (by positivity) (by
                rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * M))
            linarith
          calc (1 - (1 / (2 * M : ℝ)) ^ (k + 1)) ^ ts.length
              ≤ (Real.exp (-((1 / (2 * M : ℝ)) ^ (k + 1)))) ^ ts.length :=
                pow_le_pow_left₀ hnn hbase ts.length
            _ = Real.exp ((ts.length : ℕ) * (-((1 / (2 * M : ℝ)) ^ (k + 1)))) :=
                (Real.exp_natCast_mul _ _).symm
            _ = Real.exp (-(ts.length : ℝ) * (1 / (2 * M : ℝ)) ^ (k + 1)) := by ring_nf
        have hexp2 : Real.exp (-(ts.length : ℝ) * (1 / (2 * M : ℝ)) ^ (k + 1)) ≤
            Real.exp (-(b : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hmR : (b : ℝ) * (2 * M : ℝ) ^ (k + 1) ≤ (ts.length : ℝ) := by exact_mod_cast hm
          have hpos : (0 : ℝ) < (2 * M : ℝ) ^ (k + 1) := by positivity
          have hdiv : (b : ℝ) ≤ (ts.length : ℝ) * (1 / (2 * M : ℝ)) ^ (k + 1) := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
            exact hmR
          linarith
        exact h1.trans (h2.trans (hexp1.trans (hexp2.trans (exp_neg_nat_le_half_pow b))))
      · -- Case 2: Small cover `S` with `S.card ≤ sbiCover M (k + 1) b`.
        let b' := b + sbiCover M (k + 1) b
        have hbad_sub : ∀ ω : V → Fin (2 * M),
            ¬ HasShallowTree F' (decodeRestrict M ω) (sbiHeight M (k + 1) b) →
              ∃ α : S → Bool,
                ¬ HasShallowTree (substFinset F' S α) (decodeRestrict M ω) (sbiHeight M k b') := by
          intro ω hbad
          by_contra hall
          push Not at hall
          apply hbad
          choose T hTd hTc using hall
          let leafTree : (V → Bool) → DecisionTree V Bool :=
            fun acc => T (fun v => acc v.val)
          let Tbig := queryList (decodeRestrict M ω) S.toList leafTree (fun _ => false)
          refine ⟨Tbig, ?_, fun x => ?_⟩
          · calc Tbig.depth ≤ S.toList.length + sbiHeight M k b' :=
                  depth_queryList_le _ _ _ _ _ fun acc => hTd (fun v => acc v.val)
              _ = S.card + sbiHeight M k b' := by rw [Finset.length_toList]
              _ ≤ sbiCover M (k + 1) b + sbiHeight M k b' := Nat.add_le_add_right hScard _
              _ = sbiHeight M (k + 1) b := rfl
          · obtain ⟨α, hαL, -, hev⟩ :=
              eval_queryList (decodeRestrict M ω) S.toList leafTree (fun _ => false) x
            rw [hev]
            dsimp only [leafTree]
            rw [hTc (fun v => α v.val) x]
            exact eval_substFinset F' S (fun v => α v.val) fun v hv =>
              (hαL v (Finset.mem_toList.mpr hv)).symm
        have h1 := restrictProb_mono hbad_sub
        have h2 := restrictProb_exists_le
          (fun (α : S → Bool) ω =>
            ¬ HasShallowTree (substFinset F' S α) (decodeRestrict M ω) (sbiHeight M k b'))
        have h3 : ∑ α : S → Bool,
            restrictProb M (fun ω =>
              ¬ HasShallowTree (substFinset F' S α) (decodeRestrict M ω) (sbiHeight M k b')) ≤
            ∑ _α : S → Bool, (1 / 2 : ℝ) ^ b' := by
          refine Finset.sum_le_sum fun α _ => ?_
          exact sbiSwitching_prob_le hM k b' (substFinset F' S α)
            (substFinset_width_le (fun t ht => (hF'spec t ht).2) hScov α)
        have h4 : ∑ _α : S → Bool, (1 / 2 : ℝ) ^ b' ≤ (1 / 2 : ℝ) ^ b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, nsmul_eq_mul]
          have hpow : ((2 ^ S.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (sbiCover M (k + 1) b) := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) hScard
          calc ((2 ^ S.card : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b'
              ≤ (2 : ℝ) ^ (sbiCover M (k + 1) b) * (1 / 2 : ℝ) ^ (b + sbiCover M (k + 1) b) :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = (1 / 2 : ℝ) ^ b := by
                rw [pow_add]
                have hcancel : (2 : ℝ) ^ (sbiCover M (k + 1) b) *
                    (1 / 2 : ℝ) ^ (sbiCover M (k + 1) b) = 1 := by
                  rw [← mul_pow]; norm_num
                calc (2 : ℝ) ^ sbiCover M (k + 1) b *
                      ((1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ sbiCover M (k + 1) b)
                    = ((2 : ℝ) ^ sbiCover M (k + 1) b *
                        (1 / 2 : ℝ) ^ sbiCover M (k + 1) b) * (1 / 2 : ℝ) ^ b := by ring
                  _ = (1 / 2 : ℝ) ^ b := by rw [hcancel, one_mul]
        exact h1.trans (h2.trans (h3.trans h4))

/-! ### Section 3: Existence of unsatisfiable expanding `w`-CNFs and restriction survival -/

/-- A `w`-clause on `Fin n` represented as an injection `Fin w → Fin n` and a sign vector. -/
abbrev WClause (n w : ℕ) : Type :=
  { f : Fin w → Fin n // Function.Injective f } × (Fin w → Bool)

/-- Convert a `WClause` to a `Clause (Fin n)`. -/
@[expose] def WClause.toClause {n w : ℕ} : WClause n w → Clause (Fin n)
  | (f, s) => (List.finRange w).map fun i => (f.val i, s i)

/-- Convert a family of `m` `w`-clauses to a `CNF (Fin n)`. -/
@[expose] def toCNF {n w m : ℕ} (Φ : Fin m → WClause n w) : CNF (Fin n) :=
  (List.finRange m).map fun i => (Φ i).toClause

private lemma WClause.length_toClause {n w : ℕ} (c : WClause n w) :
    c.toClause.length = w := by
  rcases c with ⟨f, s⟩
  simp [WClause.toClause]

private lemma WClause.clauseVars_eq_image {n w : ℕ} (c : WClause n w) :
    clauseVars c.toClause = Finset.univ.image c.1.val := by
  rcases c with ⟨f, s⟩
  ext v
  simp [clauseVars, WClause.toClause, Finset.mem_image]

private lemma WClause.card_clauseVars {n w : ℕ} (c : WClause n w) :
    (clauseVars c.toClause).card = w := by
  rw [WClause.clauseVars_eq_image, Finset.card_image_of_injective _ c.1.property, Finset.card_univ,
    Fintype.card_fin]

private lemma card_inj_fin (n w : ℕ) :
    Fintype.card { f : Fin w → Fin n // Function.Injective f } = Nat.descFactorial n w := by
  have hEq : Fintype.card { f : Fin w → Fin n // Function.Injective f } =
      Fintype.card (Fin w ↪ Fin n) :=
    Fintype.card_congr
      { toFun := fun f => ⟨f.val, f.property⟩
        invFun := fun f => ⟨f.toFun, f.inj'⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hEq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma card_WClause (n w : ℕ) :
    Fintype.card (WClause n w) = Nat.descFactorial n w * 2 ^ w := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, card_inj_fin]

private lemma card_WClause_sat (n w : ℕ) (σ : Fin n → Bool) :
    (Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true).card =
      Nat.descFactorial n w * (2 ^ w - 1) := by
  classical
  let badSign : { f : Fin w → Fin n // Function.Injective f } → (Fin w → Bool) :=
    fun f i => !(σ (f.val i))
  have hiff : ∀ c : WClause n w, c.toClause.eval σ = true ↔ c.2 ≠ badSign c.1 := by
    intro ⟨f, s⟩
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, hlv⟩ heq
      simp only [WClause.toClause, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      have hsi := congrFun heq i
      simp only [badSign] at hsi
      rw [hsi] at hlv
      cases h : σ (f.val i) <;> simp [h] at hlv
    · intro hne
      have hex : ∃ i, s i ≠ !(σ (f.val i)) := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨(f.val i, s i), ?_, ?_⟩
      · simp only [WClause.toClause, List.mem_map, List.mem_finRange, true_and]
        exact ⟨i, rfl⟩
      · cases h1 : σ (f.val i) <;> cases h2 : s i <;> simp [h1, h2] at hi ⊢
  have hsum : (Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true).card +
      (Finset.univ.filter fun c : WClause n w => c.2 = badSign c.1).card =
      Fintype.card (WClause n w) := by
    have hcomp : (Finset.univ.filter fun c : WClause n w => c.toClause.eval σ = true) =
        Finset.univ.filter fun c : WClause n w => ¬ (c.2 = badSign c.1) := by
      ext c; simp [hiff]
    rw [hcomp, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hbad : (Finset.univ.filter fun c : WClause n w => c.2 = badSign c.1).card =
      Nat.descFactorial n w := by
    rw [← card_inj_fin n w, ← Finset.card_univ]
    refine Finset.card_bij (fun c _ => c.1) (fun _ _ => mem_univ _) ?_ ?_
    · intro ⟨f₁, s₁⟩ h₁ ⟨f₂, s₂⟩ h₂ hfeq
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      cases hfeq
      simp [h₁, h₂]
    · intro f _
      exact ⟨(f, badSign f), by simp, rfl⟩
  rw [hbad, card_WClause] at hsum
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by omega)
  have hmul : Nat.descFactorial n w * (2 ^ w - 1) + Nat.descFactorial n w =
      Nat.descFactorial n w * 2 ^ w := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hpow)
  omega

private lemma card_WClause_subset (n w : ℕ) (U : Finset (Fin n)) :
    (Finset.univ.filter fun c : WClause n w => clauseVars c.toClause ⊆ U).card =
      Nat.descFactorial U.card w * 2 ^ w := by
  classical
  have hiff : ∀ c : WClause n w, clauseVars c.toClause ⊆ U ↔ ∀ i, c.1.val i ∈ U := by
    intro c
    rw [WClause.clauseVars_eq_image, Finset.image_subset_iff]
    simp
  have hcard : Fintype.card ((Fin w ↪ U) × (Fin w → Bool)) =
      Nat.descFactorial U.card w * 2 ^ w := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_bij
    (fun c hc =>
      (⟨fun i => ⟨c.1.val i, (hiff c).mp (Finset.mem_filter.mp hc).2 i⟩,
        fun i j hij => c.1.property (congrArg Subtype.val hij)⟩, c.2))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro ⟨⟨f₁, hf₁⟩, s₁⟩ _ ⟨⟨f₂, hf₂⟩, s₂⟩ _ h
    have hs : s₁ = s₂ := congrArg Prod.snd h
    have hf : f₁ = f₂ := funext fun i => by
      have hi := congrFun (congrArg (fun p => (p.1 : Fin w → U)) h) i
      exact congrArg Subtype.val hi
    subst hs hf; rfl
  · intro ⟨g, s⟩ _
    refine ⟨(⟨fun i => (g i).val, fun i j hij => g.injective (Subtype.ext hij)⟩, s), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, hiff]
      intro i; exact (g i).property
    · ext i <;> rfl

private lemma descFactorial_div_le_pow {t n : ℕ} (htn : t ≤ n) :
    ∀ w ≤ n, (Nat.descFactorial t w : ℝ) / (Nat.descFactorial n w : ℝ) ≤
      ((t : ℝ) / (n : ℝ)) ^ w
  | 0, _ => by simp
  | w + 1, hw => by
    by_cases htw : t < w + 1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr htw, Nat.cast_zero, zero_div]
      positivity
    · push Not at htw
      have ih := descFactorial_div_le_pow htn w (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_comm, pow_succ']
      have hfac : ((t - w : ℕ) : ℝ) / ((n - w : ℕ) : ℝ) ≤ (t : ℝ) / (n : ℝ) := by
        have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnw : (0 : ℝ) < ((n - w : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - w)
        rw [div_le_div_iff₀ hnw hn]
        have hnat : (t - w) * n ≤ t * (n - w) := by
          have : w * t ≤ w * n := Nat.mul_le_mul_left w htn
          zify [show w ≤ t by omega, show w ≤ n by omega]
          nlinarith
        exact_mod_cast hnat
      exact mul_le_mul hfac ih (by positivity) (by positivity)

/-- Explicit expansion denominator `c_inv w`: ensures `r = n / c_inv w` gives `< 1/2` failure
probability for variable expansion of random `w`-CNFs with `2 ^ w * n` clauses. -/
@[expose] def expandDenom (w : ℕ) : ℕ :=
  w * (4 * 3 * 2 ^ w * 3 ^ w * w) ^ 2

/-- **Existence of an unsatisfiable expanding `w`-CNF** with `m = 2 ^ w * n` clauses:
for `w ≥ 8` and `n ≥ max w 3`, there exists `Φ : Fin (2 ^ w * n) → WClause n w` that is
unsatisfiable and satisfies `2 * |vars(I)| > (2 * w - 3) * |I|` for all
`1 ≤ |I| ≤ n / expandDenom w`. -/
theorem exists_unsat_expanding_wcnf {n w : ℕ} (hw : 8 ≤ w) (hwn : w ≤ n) (hn3 : 3 ≤ n) :
    ∃ Φ : Fin (2 ^ w * n) → WClause n w,
      ¬ (toCNF Φ).Satisfiable ∧
      ∀ I : Finset (Fin (2 ^ w * n)), 1 ≤ I.card → I.card ≤ n / expandDenom w →
        (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card := by
  classical
  let m := 2 ^ w * n
  let r := n / expandDenom w
  let Ω := Fin m → WClause n w
  have hcardW_pos : 0 < Fintype.card (WClause n w) := by
    rw [card_WClause]
    exact Nat.mul_pos (Nat.descFactorial_pos.mpr hwn) (by positivity)
  have htot_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast pow_pos hcardW_pos m
  have htot_eq : (Fintype.card Ω : ℝ) = ((Nat.descFactorial n w : ℝ) * (2 : ℝ) ^ w) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, card_WClause]
    push_cast; rfl
  -- Part 1: Satisfiable formulas occupy strictly less than `1/2` of `Ω`.
  let BadSat : Finset Ω := Finset.univ.filter fun Φ => (toCNF Φ).Satisfiable
  have hBadSat : (BadSat.card : ℝ) / (Fintype.card Ω : ℝ) < 1 / 2 := by
    have hsub : BadSat ⊆ Finset.univ.biUnion fun σ : Fin n → Bool =>
        Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true := by
      intro Φ hΦ
      obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hΦ).2
      exact Finset.mem_biUnion.mpr ⟨σ, mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
    have hσ_card : ∀ σ : Fin n → Bool,
        (Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true).card =
          (Nat.descFactorial n w * (2 ^ w - 1)) ^ m := by
      intro σ
      have hiff : ∀ Φ : Ω, (toCNF Φ).eval σ = true ↔ ∀ i : Fin m, (Φ i).toClause.eval σ = true := by
        intro Φ
        simp [toCNF, CNF.eval_eq_true_iff]
      have hEq : (Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true).card =
          Fintype.card (Fin m → { c : WClause n w // c.toClause.eval σ = true }) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun Φ hΦ i => ⟨Φ i, (hiff Φ).mp (Finset.mem_filter.mp hΦ).2 i⟩)
          (fun _ _ => mem_univ _) ?_ ?_
        · intro Φ₁ _ Φ₂ _ h
          funext i
          exact congrArg Subtype.val (congrFun h i)
        · intro g _
          refine ⟨fun i => (g i).val, ?_, by funext i; rfl⟩
          simp only [mem_filter, mem_univ, true_and, hiff]
          exact fun i => (g i).property
      rw [hEq, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
      congr 1
      exact card_WClause_sat n w σ
    have hle1 : (BadSat.card : ℝ) ≤
        ∑ _σ : Fin n → Bool, (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) := by
      have hcard_le := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc (BadSat.card : ℝ)
          ≤ ((∑ σ : Fin n → Bool,
                (Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true).card : ℕ) : ℝ) := by
            exact_mod_cast hcard_le
        _ = ∑ σ : Fin n → Bool,
              ((Finset.univ.filter fun Φ : Ω => (toCNF Φ).eval σ = true).card : ℝ) := by
            rw [Nat.cast_sum]
        _ = ∑ _σ : Fin n → Bool, (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            exact_mod_cast hσ_card σ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul] at hle1
    have hratio : (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) / (Fintype.card Ω : ℝ) =
        (1 - 1 / (2 : ℝ) ^ w) ^ m := by
      rw [htot_eq, Nat.cast_pow, ← div_pow]
      congr 1
      have hdf : (0 : ℝ) < (Nat.descFactorial n w : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr hwn
      have h2w : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      have hsub1 : ((2 ^ w - 1 : ℕ) : ℝ) = (2 : ℝ) ^ w - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; norm_num
      rw [Nat.cast_mul, hsub1, mul_div_mul_left _ _ hdf.ne', sub_div, div_self h2w.ne']
    have hexp : (1 - 1 / (2 : ℝ) ^ w) ^ m ≤ Real.exp (-(n : ℝ)) := by
      have h1 : 1 - 1 / (2 : ℝ) ^ w ≤ Real.exp (-(1 / (2 : ℝ) ^ w)) := by
        have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ w))
        linarith
      have hnn : 0 ≤ 1 - 1 / (2 : ℝ) ^ w := by
        have : 1 / (2 : ℝ) ^ w ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow w 2 (by omega)
        linarith
      calc (1 - 1 / (2 : ℝ) ^ w) ^ m
          ≤ (Real.exp (-(1 / (2 : ℝ) ^ w))) ^ m := pow_le_pow_left₀ hnn h1 m
        _ = Real.exp ((m : ℕ) * (-(1 / (2 : ℝ) ^ w))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (-(n : ℝ)) := by
            congr 1
            simp only [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h2w : (2 : ℝ) ^ w ≠ 0 := by positivity
            field_simp [h2w]
    have h2e : (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) < 1 / 2 := by
      have hq : (2 : ℝ) * Real.exp (-1) < 3 / 4 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 1)]
        linarith
      have hrew : (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) = ((2 : ℝ) * Real.exp (-1)) ^ n := by
        rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
      rw [hrew]
      calc ((2 : ℝ) * Real.exp (-1)) ^ n
          < (3 / 4 : ℝ) ^ n := pow_lt_pow_left₀ hq (by positivity) (by omega)
        _ ≤ (3 / 4 : ℝ) ^ 3 := pow_le_pow_of_le_one (by positivity) (by norm_num) hn3
        _ < 1 / 2 := by norm_num
    calc (BadSat.card : ℝ) / (Fintype.card Ω : ℝ)
        ≤ (((2 ^ n : ℕ) : ℝ) * (((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ)) /
            (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right hle1 htot_pos.le
      _ = (2 : ℝ) ^ n * ((((Nat.descFactorial n w * (2 ^ w - 1)) ^ m : ℕ) : ℝ) /
            (Fintype.card Ω : ℝ)) := by rw [mul_div_assoc]; norm_cast
      _ = (2 : ℝ) ^ n * (1 - 1 / (2 : ℝ) ^ w) ^ m := by rw [hratio]
      _ ≤ (2 : ℝ) ^ n * Real.exp (-(n : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ < 1 / 2 := h2e
  -- Part 2: Non-expanding formulas occupy strictly less than `1/2` of `Ω`.
  let BadExp : Finset Ω := Finset.univ.filter fun Φ =>
    ∃ I : Finset (Fin m), 1 ≤ I.card ∧ I.card ≤ r ∧
      2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card ≤ (2 * w - 3) * I.card
  have hBadExp : (BadExp.card : ℝ) / (Fintype.card Ω : ℝ) < 1 / 2 := by
    let Cexp : ℕ := 4 * 3 * 2 ^ w * 3 ^ w * w
    have hCexp_pos : 0 < Cexp := by positivity
    have hr_bound : w * r * Cexp ^ 2 ≤ n := by
      calc w * r * Cexp ^ 2 = r * (w * Cexp ^ 2) := by ring
        _ ≤ n := by
            simpa only [r, expandDenom, Cexp] using Nat.div_mul_le_self n (expandDenom w)
    -- For each `s ∈ Icc 1 r`, bound the bad formulas at size `s` by `(1 / 4) ^ s`.
    let BadAt : ℕ → Finset Ω := fun s =>
      Finset.univ.filter fun Φ =>
        ∃ I : Finset (Fin m), I.card = s ∧
          2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card ≤ (2 * w - 3) * s
    have hsub_exp : BadExp ⊆ (Finset.Icc 1 r).biUnion BadAt := by
      intro Φ hΦ
      simp only [BadExp, mem_filter, mem_univ, true_and] at hΦ
      obtain ⟨I, hI1, hIr, hcardI⟩ := hΦ
      exact Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨hI1, hIr⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, I, rfl, hcardI⟩⟩
    have hBadAt_le : ∀ s ∈ Finset.Icc 1 r,
        ((BadAt s).card : ℝ) / (Fintype.card Ω : ℝ) ≤ (1 / 4 : ℝ) ^ s := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      obtain ⟨hs1, hsr⟩ := hs
      let t := (2 * w - 3) * s / 2
      have h2t_le : 2 * t ≤ (2 * w - 3) * s := Nat.mul_div_le _ 2
      have htws : t ≤ w * s := by
        have hmul : (2 * w - 3) * s ≤ 2 * (w * s) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right s (Nat.sub_le _ _)
        omega
      have htn : t ≤ n := by
        have h2 : w * s ≤ w * r := Nat.mul_le_mul_left w hsr
        have h3 : w * r ≤ n := by nlinarith [Nat.one_le_pow 2 Cexp hCexp_pos]
        omega
      have ht_pos : 1 ≤ t := by
        have h2w3 : 2 ≤ 2 * w - 3 := by omega
        have h1 : 2 ≤ (2 * w - 3) * s := by nlinarith
        exact Nat.div_pos h1 (by omega)
      -- Every `Φ ∈ BadAt s` falls into a pair `(I, U)` with `|I| = s` and `|U| = t`.
      let Pairs := (Finset.powersetCard s (Finset.univ : Finset (Fin m))) ×ˢ
        (Finset.powersetCard t (Finset.univ : Finset (Fin n)))
      have hsub_pairs : BadAt s ⊆ Pairs.biUnion fun p =>
          Finset.univ.filter fun Φ : Ω => ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2 := by
        intro Φ hΦ
        simp only [BadAt, mem_filter, mem_univ, true_and] at hΦ
        obtain ⟨I, hIs, hUle⟩ := hΦ
        let Vset := I.biUnion fun i => clauseVars (Φ i).toClause
        have hVle : Vset.card ≤ t :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
        have htn' : t ≤ Fintype.card (Fin n) := by simpa using htn
        obtain ⟨U, hVsub, hUcard⟩ := Finset.exists_superset_card_eq hVle htn'
        refine Finset.mem_biUnion.mpr ⟨(I, U), ?_, ?_⟩
        · simp [Pairs, Finset.mem_powersetCard, hIs, hUcard]
        · simp only [mem_filter, mem_univ, true_and]
          intro i hi
          exact (Finset.subset_biUnion_of_mem _ hi).trans hVsub
      have hpair_card : ∀ p ∈ Pairs,
          ((Finset.univ.filter fun Φ : Ω =>
              ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ) / (Fintype.card Ω : ℝ) ≤
            ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
        intro ⟨I, U⟩ hp
        simp only [Pairs, mem_product, Finset.mem_powersetCard] at hp
        obtain ⟨⟨_, hIs⟩, ⟨_, hUt⟩⟩ := hp
        have hcard_eq : (Finset.univ.filter fun Φ : Ω =>
            ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U).card =
            (Nat.descFactorial U.card w * 2 ^ w) ^ I.card *
              (Fintype.card (WClause n w)) ^ (Iᶜ : Finset (Fin m)).card := by
          have h1 : Fintype.card ({i // i ∈ I} →
              {c : WClause n w // clauseVars c.toClause ⊆ U}) =
              (Nat.descFactorial U.card w * 2 ^ w) ^ I.card := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype, card_WClause_subset]
          have h2 : Fintype.card ({i // i ∉ I} → WClause n w) =
              (Fintype.card (WClause n w)) ^ (Iᶜ : Finset (Fin m)).card := by
            rw [Fintype.card_fun, Fintype.card_subtype]
            congr 1; congr 1; ext i; simp
          rw [← h1, ← h2, ← Fintype.card_prod, ← Finset.card_univ]
          refine Finset.card_bij
            (fun Φ hΦ =>
              (fun i => ⟨Φ i.val, (Finset.mem_filter.mp hΦ).2 i.val i.property⟩, fun i => Φ i.val))
            (fun _ _ => mem_univ _) ?_ ?_
          · intro Φ₁ _ Φ₂ _ h
            funext i
            by_cases hi : i ∈ I
            · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨i, hi⟩)
            · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
          · intro ⟨g, h⟩ _
            refine ⟨fun i => if hi : i ∈ I then (g ⟨i, hi⟩).val else h ⟨i, hi⟩, ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]
              intro i hi; simp [hi, (g ⟨i, hi⟩).property]
            · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
              · exact Subtype.ext (by simp [i.property])
              · simp [i.property]
        have hIc : I.card + (Iᶜ : Finset (Fin m)).card = m := by
          simp [Finset.card_add_card_compl]
        have hratio : ((Finset.univ.filter fun Φ : Ω =>
            ∀ i ∈ I, clauseVars (Φ i).toClause ⊆ U).card : ℝ) / (Fintype.card Ω : ℝ) =
            ((Nat.descFactorial t w : ℝ) / (Nat.descFactorial n w : ℝ)) ^ s := by
          rw [hcard_eq, hIs, hUt]
          have htot' : (Fintype.card Ω : ℝ) =
              (Fintype.card (WClause n w) : ℝ) ^ s *
                (Fintype.card (WClause n w) : ℝ) ^ (Iᶜ : Finset (Fin m)).card := by
            rw [← pow_add, ← hIs, hIc, Fintype.card_fun, Fintype.card_fin]
            push_cast; rfl
          rw [htot', Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
            mul_div_mul_right _ _ (by positivity), ← div_pow]
          congr 1
          rw [card_WClause, Nat.cast_mul, Nat.cast_mul,
            mul_div_mul_right _ _ (by positivity)]
        rw [hratio, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (descFactorial_div_le_pow htn w hwn) s
      have hcard_pairs : (Pairs.card : ℝ) = (m.choose s : ℝ) * (n.choose t : ℝ) := by
        simp [Pairs, Finset.card_product, Finset.card_powersetCard]
      have hunion : ((BadAt s).card : ℝ) / (Fintype.card Ω : ℝ) ≤
          (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
        have h1 : ((BadAt s).card : ℝ) ≤ ∑ p ∈ Pairs,
            ((Finset.univ.filter fun Φ : Ω =>
              ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_pairs).trans Finset.card_biUnion_le
        calc ((BadAt s).card : ℝ) / (Fintype.card Ω : ℝ)
            ≤ (∑ p ∈ Pairs, ((Finset.univ.filter fun Φ : Ω =>
                ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ)) / (Fintype.card Ω : ℝ) :=
              div_le_div_of_nonneg_right h1 htot_pos.le
          _ = ∑ p ∈ Pairs, (((Finset.univ.filter fun Φ : Ω =>
                ∀ i ∈ p.1, clauseVars (Φ i).toClause ⊆ p.2).card : ℝ) / (Fintype.card Ω : ℝ)) :=
              Finset.sum_div ..
          _ ≤ ∑ _p ∈ Pairs, ((t : ℝ) / (n : ℝ)) ^ (w * s) := Finset.sum_le_sum hpair_card
          _ = (Pairs.card : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (w * s) := by
              rw [hcard_pairs]
      -- Bound `(m.choose s) * (n.choose t) * (t / n) ^ (w * s) ≤ (1 / 4) ^ s`.
      have hchoose3 (a b : ℕ) : (a.choose b : ℝ) ≤ (3 * (a : ℝ) / (b : ℝ)) ^ b := by
        rcases eq_or_ne b 0 with rfl | hb
        · simp
        have hbpos : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero hb)
        have hfac_pos : (0 : ℝ) < b.factorial := Nat.cast_pos.2 (Nat.factorial_pos b)
        have hdesc : (b.factorial : ℝ) * (a.choose b : ℝ) ≤ (a : ℝ) ^ b := by
          exact_mod_cast
            (Nat.descFactorial_eq_factorial_mul_choose a b ▸ Nat.descFactorial_le_pow a b)
        have hch : (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) :=
          (le_div_iff₀' hfac_pos).2 hdesc
        have hexp : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ (3 : ℝ) ^ b := by
          have h1 := Real.pow_div_factorial_le_exp (b : ℝ) hbpos.le b
          have h2 : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by rw [← Real.exp_natCast_mul, mul_one]
          have h3 : (Real.exp 1) ^ b ≤ (3 : ℝ) ^ b :=
            pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) b
          linarith
        calc (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) := hch
          _ = ((a : ℝ) / (b : ℝ)) ^ b * ((b : ℝ) ^ b / (b.factorial : ℝ)) := by
              rw [div_pow, div_mul_div_comm, mul_comm ((b : ℝ) ^ b),
                mul_div_mul_right _ _ (pow_ne_zero b hbpos.ne')]
          _ ≤ ((a : ℝ) / (b : ℝ)) ^ b * (3 : ℝ) ^ b :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (3 * (a : ℝ) / (b : ℝ)) ^ b := by rw [← mul_pow]; congr 1; ring
      have hms : (m.choose s : ℝ) ≤ (3 * (m : ℝ) / (s : ℝ)) ^ s := hchoose3 m s
      have hnt : (n.choose t : ℝ) ≤ (3 * (n : ℝ) / (t : ℝ)) ^ t := hchoose3 n t
      let u := w * s - t
      have hu_ge : s ≤ 2 * (u - s) := by
        have h3s : 3 * s ≤ 2 * u := by
          have : 2 * t + 3 * s ≤ 2 * (w * s) := by
            have : (2 * w - 3) * s + 3 * s = 2 * (w * s) := by
              zify [show 3 ≤ 2 * w by omega]; ring
            linarith
          have : t + u = w * s := Nat.add_sub_of_le htws
          linarith
        omega
      have hu_add : t + s + (u - s) = w * s := by
        have htu : t + u = w * s := Nat.add_sub_of_le htws
        have hsu : s ≤ u := by omega
        omega
      have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
      have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hprod_eq :
          (3 * (m : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t *
            ((t : ℝ) / (n : ℝ)) ^ (w * s) =
          (3 * (2 : ℝ) ^ w) ^ s * (3 : ℝ) ^ t * ((t : ℝ) / (s : ℝ)) ^ s *
            ((t : ℝ) / (n : ℝ)) ^ (u - s) := by
        rw [← hu_add, pow_add, pow_add]
        have hmR : (m : ℝ) = (2 : ℝ) ^ w * (n : ℝ) := by simp [m]
        rw [hmR]
        have hc1 : (3 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t = (3 : ℝ) ^ t := by
          rw [← mul_pow]
          congr 1
          field_simp [ht_posR.ne', hn_posR.ne']
        have hc2 : (3 * ((2 : ℝ) ^ w * (n : ℝ)) / (s : ℝ)) ^ s * ((t : ℝ) / (n : ℝ)) ^ s =
            (3 * (2 : ℝ) ^ w) ^ s * ((t : ℝ) / (s : ℝ)) ^ s := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          field_simp [hs_posR.ne', hn_posR.ne']
        calc (3 * ((2 : ℝ) ^ w * (n : ℝ)) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t *
              (((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ s * ((t : ℝ) / (n : ℝ)) ^ (u - s))
            = ((3 * ((2 : ℝ) ^ w * (n : ℝ)) / (s : ℝ)) ^ s * ((t : ℝ) / (n : ℝ)) ^ s) *
              ((3 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t) *
              ((t : ℝ) / (n : ℝ)) ^ (u - s) := by ring
          _ = (3 * (2 : ℝ) ^ w) ^ s * (3 : ℝ) ^ t * ((t : ℝ) / (s : ℝ)) ^ s *
              ((t : ℝ) / (n : ℝ)) ^ (u - s) := by rw [hc1, hc2]; ring
      have h3t : (3 : ℝ) ^ t ≤ ((3 : ℝ) ^ w) ^ s := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) htws
      have hts_le : ((t : ℝ) / (s : ℝ)) ^ s ≤ (w : ℝ) ^ s := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ hs_posR]
        exact_mod_cast htws
      have htn_le : ((t : ℝ) / (n : ℝ)) ^ (u - s) ≤ (1 / (Cexp : ℝ)) ^ s := by
        have hwsn : (t : ℝ) / (n : ℝ) ≤ 1 / ((Cexp : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ hn_posR (by positivity)]
          have hnat : t * Cexp ^ 2 ≤ n := by
            have h1 : t ≤ w * r := htws.trans (Nat.mul_le_mul_left w hsr)
            exact (Nat.mul_le_mul_right _ h1).trans hr_bound
          have : (t : ℝ) * (Cexp : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnat
          linarith
        have hle1 : (t : ℝ) / (n : ℝ) ≤ 1 := hwsn.trans (by
          rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 Cexp hCexp_pos)
        have hsq : (((t : ℝ) / (n : ℝ)) ^ (u - s)) ^ 2 ≤ ((1 / (Cexp : ℝ)) ^ s) ^ 2 := by
          calc (((t : ℝ) / (n : ℝ)) ^ (u - s)) ^ 2
              = ((t : ℝ) / (n : ℝ)) ^ (2 * (u - s)) := by rw [← pow_mul, mul_comm]
            _ ≤ ((t : ℝ) / (n : ℝ)) ^ s := pow_le_pow_of_le_one (by positivity) hle1 hu_ge
            _ ≤ (1 / ((Cexp : ℝ) ^ 2)) ^ s := pow_le_pow_left₀ (by positivity) hwsn s
            _ = ((1 / (Cexp : ℝ)) ^ s) ^ 2 := by
                simp only [one_div, inv_pow, ← pow_mul, mul_comm 2 s]
        nlinarith [sq_nonneg (((t : ℝ) / (n : ℝ)) ^ (u - s) - (1 / (Cexp : ℝ)) ^ s),
          show (0 : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ (u - s) by positivity,
          show (0 : ℝ) ≤ (1 / (Cexp : ℝ)) ^ s by positivity]
      have hmain : (3 * (m : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t *
          ((t : ℝ) / (n : ℝ)) ^ (w * s) ≤ (1 / 4 : ℝ) ^ s := by
        rw [hprod_eq]
        calc (3 * (2 : ℝ) ^ w) ^ s * (3 : ℝ) ^ t * ((t : ℝ) / (s : ℝ)) ^ s *
              ((t : ℝ) / (n : ℝ)) ^ (u - s)
            ≤ (3 * (2 : ℝ) ^ w) ^ s * ((3 : ℝ) ^ w) ^ s * (w : ℝ) ^ s * (1 / (Cexp : ℝ)) ^ s := by
              gcongr
          _ = ((3 * (2 : ℝ) ^ w * (3 : ℝ) ^ w * (w : ℝ)) * (1 / (Cexp : ℝ))) ^ s := by
              rw [← mul_pow, ← mul_pow, ← mul_pow]
          _ = (1 / 4 : ℝ) ^ s := by
              congr 1
              have hC : (Cexp : ℝ) = 4 * (3 * (2 : ℝ) ^ w * (3 : ℝ) ^ w * (w : ℝ)) := by
                simp only [Cexp]; push_cast; ring
              have hpos : 3 * (2 : ℝ) ^ w * (3 : ℝ) ^ w * (w : ℝ) ≠ 0 := by positivity
              rw [hC]; field_simp [hpos]
      exact hunion.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul hms hnt (Nat.cast_nonneg _) (by positivity)) (by positivity)).trans hmain)
    -- Sum `(1 / 4) ^ s` over `s = 1..r` gives `≤ 1 / 3 < 1 / 2`.
    have hgeom : ∑ s ∈ Finset.Icc 1 r, (1 / 4 : ℝ) ^ s < 1 / 2 := by
      have hsum_eq : ∀ N : ℕ, ∑ s ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ s =
          (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, pow_succ]
          ring
      rw [hsum_eq r]
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ r := by positivity
      linarith
    have hcard_le : (BadExp.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 r, ((BadAt s).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_exp).trans Finset.card_biUnion_le
    calc (BadExp.card : ℝ) / (Fintype.card Ω : ℝ)
        ≤ (∑ s ∈ Finset.Icc 1 r, ((BadAt s).card : ℝ)) / (Fintype.card Ω : ℝ) :=
          div_le_div_of_nonneg_right hcard_le htot_pos.le
      _ = ∑ s ∈ Finset.Icc 1 r, (((BadAt s).card : ℝ) / (Fintype.card Ω : ℝ)) :=
          Finset.sum_div ..
      _ ≤ ∑ s ∈ Finset.Icc 1 r, (1 / 4 : ℝ) ^ s := Finset.sum_le_sum hBadAt_le
      _ < 1 / 2 := hgeom
  -- Combine Part 1 and Part 2: `|BadSat ∪ BadExp| < |Ω|`.
  have hlt : (BadSat ∪ BadExp).card < Fintype.card Ω := by
    have hR : ((BadSat ∪ BadExp).card : ℝ) < (Fintype.card Ω : ℝ) := by
      have hu : ((BadSat ∪ BadExp).card : ℝ) ≤ (BadSat.card : ℝ) + (BadExp.card : ℝ) := by
        exact_mod_cast Finset.card_union_le BadSat BadExp
      have hsum : (BadSat.card : ℝ) / (Fintype.card Ω : ℝ) +
          (BadExp.card : ℝ) / (Fintype.card Ω : ℝ) < 1 := by linarith
      rw [← add_div, div_lt_one htot_pos] at hsum
      linarith
    exact_mod_cast hR
  have hne : (Finset.univ \ (BadSat ∪ BadExp)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : (Finset.univ : Finset Ω) ⊆ BadSat ∪ BadExp :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨Φ, hΦ⟩ := hne
  simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or, BadSat, BadExp, mem_filter] at hΦ
  refine ⟨Φ, hΦ.1, fun I hI1 hIr => ?_⟩
  by_contra hle
  push Not at hle
  exact hΦ.2 ⟨I, hI1, hIr, hle⟩

/-- Probability that a fixed `q`-subset of variables is all fixed by `decodeRestrict M ω`. -/
private lemma restrictProb_all_fixed {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (hM : 1 ≤ M) :
    ∀ (S : Finset V),
      restrictProb M (fun ω => ∀ v ∈ S, decodeCoord M (ω v) ≠ none) = (1 / (M : ℝ)) ^ S.card := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hden : (0 : ℝ) < (2 * M : ℝ) ^ Fintype.card V := by positivity
    simp only [restrictProb, prodProb, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.card_empty,
      pow_zero]
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, div_self hden.ne']
  | @insert v S hv ih =>
    have hdisj : Disjoint ({v} : Finset V) S := Finset.disjoint_singleton_left.mpr hv
    have hiff : ∀ ω : V → Fin (2 * M),
        (∀ u ∈ insert v S, decodeCoord M (ω u) ≠ none) ↔
          (decodeCoord M (ω v) ≠ none ∧ ∀ u ∈ S, decodeCoord M (ω u) ≠ none) := by
      intro ω; simp
    rw [restrictProb_eq_of_iff hiff, restrictProb_and_of_disjoint hM hdisj
      (fun ω₁ ω₂ h => by rw [h v (mem_singleton_self v)])
      (fun ω₁ ω₂ h => forall₂_congr fun u hu => by rw [h u hu])]
    rw [restrictProb_single hM v (fun a => decodeCoord M a ≠ none),
      card_decodeCoord_ne_none hM, Nat.cast_ofNat, ih, Finset.card_insert_of_notMem hv, pow_succ']
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    congr 1
    field_simp [hMpos.ne']

/-- Probability that a formula `Φ : Fin m → WClause n w` has some clause with at least `q`
variables fixed by `decodeRestrict M ω`. -/
theorem restrictProb_clause_damaged_le {n w m M q : ℕ} (hM : 1 ≤ M)
    (Φ : Fin m → WClause n w) :
    restrictProb M (fun ω =>
      ∃ i : Fin m, q ≤ ((clauseVars (Φ i).toClause).filter
        fun v => decodeCoord M (ω v) ≠ none).card) ≤
      (m : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ q := by
  classical
  have h1 := restrictProb_exists_le (M := M) (fun (i : Fin m) ω =>
    q ≤ ((clauseVars (Φ i).toClause).filter fun v => decodeCoord M (ω v) ≠ none).card)
  have hper : ∀ i : Fin m,
      restrictProb M (fun ω =>
        q ≤ ((clauseVars (Φ i).toClause).filter fun v => decodeCoord M (ω v) ≠ none).card) ≤
        (2 : ℝ) ^ w / (M : ℝ) ^ q := by
    intro i
    let Vc := clauseVars (Φ i).toClause
    have hsub : ∀ ω : Fin n → Fin (2 * M),
        q ≤ (Vc.filter fun v => decodeCoord M (ω v) ≠ none).card →
          ∃ S : { S // S ∈ Finset.powersetCard q Vc },
            ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none := by
      intro ω hq
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hq
      refine ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩⟩, ?_⟩
      intro v hv
      exact (Finset.mem_filter.mp (hSsub hv)).2
    have h2 := restrictProb_mono hsub
    have h3 := restrictProb_exists_le (M := M)
      (fun (S : { S // S ∈ Finset.powersetCard q Vc }) ω =>
        ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none)
    have h4 : ∑ S : { S // S ∈ Finset.powersetCard q Vc },
        restrictProb M (fun ω => ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none) =
        ((w.choose q : ℕ) : ℝ) * (1 / (M : ℝ)) ^ q := by
      calc ∑ S : { S // S ∈ Finset.powersetCard q Vc },
            restrictProb M (fun ω => ∀ v ∈ S.val, decodeCoord M (ω v) ≠ none)
          = ∑ S : { S // S ∈ Finset.powersetCard q Vc }, (1 / (M : ℝ)) ^ q := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [restrictProb_all_fixed hM S.val, (Finset.mem_powersetCard.mp S.property).2]
        _ = ((Finset.powersetCard q Vc).card : ℝ) * (1 / (M : ℝ)) ^ q := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ = ((w.choose q : ℕ) : ℝ) * (1 / (M : ℝ)) ^ q := by
              rw [Finset.card_powersetCard, WClause.card_clauseVars]
    have hch : (w.choose q : ℝ) ≤ (2 : ℝ) ^ w := by
      exact_mod_cast Nat.choose_le_two_pow w q
    calc restrictProb M (fun ω =>
            q ≤ (Vc.filter fun v => decodeCoord M (ω v) ≠ none).card)
        ≤ ((w.choose q : ℕ) : ℝ) * (1 / (M : ℝ)) ^ q := h2.trans (h3.trans h4.le)
      _ ≤ (2 : ℝ) ^ w * (1 / (M : ℝ)) ^ q := mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (2 : ℝ) ^ w / (M : ℝ) ^ q := by rw [one_div, inv_pow, div_eq_mul_inv]
  calc restrictProb M (fun ω =>
          ∃ i : Fin m, q ≤ ((clauseVars (Φ i).toClause).filter
            fun v => decodeCoord M (ω v) ≠ none).card)
      ≤ ∑ _i : Fin m, (2 : ℝ) ^ w / (M : ℝ) ^ q :=
        h1.trans (Finset.sum_le_sum fun i _ => hper i)
    _ = (m : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- When an expanding `w`-CNF (`w ≥ 8`) is hit by a restriction `ρ` that fixes fewer than `w / 4`
variables in every clause, the restricted CNF still requires resolution width `> r / 2`. -/
theorem not_refutableInWidth_restrictBy_of_goodRestrict {n w m r : ℕ}
    (hw : 8 ≤ w) (hr : 2 ≤ r) (Φ : Fin m → WClause n w)
    (hexp : ∀ I : Finset (Fin m), 1 ≤ I.card → I.card ≤ r →
      (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card)
    (ρ : PartialAssignment (Fin n))
    (hgood : ∀ i : Fin m,
      ((clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none).card ≤ w / 4) :
    ¬ ((toCNF Φ).restrictBy ρ).RefutableInWidth (r / 2) := by
  classical
  let ψ := (toCNF Φ).restrictBy ρ
  -- Pick an injective preimage `pre : Clause → Fin m` for every clause `c ∈ ψ.toFinset`.
  have hpre_ex : ∀ c ∈ ψ.toFinset, ∃ i : Fin m,
      (∀ l ∈ (Φ i).toClause, ρ l.1 ≠ some l.2) ∧
      c = (Φ i).toClause.filter fun l => decide (ρ l.1 = none) := by
    intro c hc
    rw [List.mem_toFinset] at hc
    obtain ⟨d, hd, hsat, rfl⟩ := CNF.mem_restrictBy.mp hc
    simp only [toCNF, List.mem_map, List.mem_finRange, true_and] at hd
    obtain ⟨i, rfl⟩ := hd
    exact ⟨i, hsat, rfl⟩
  let pre : (c : Clause (Fin n)) → c ∈ ψ.toFinset → Fin m := fun c hc =>
    Classical.choose (hpre_ex c hc)
  have hpre_eq : ∀ c (hc : c ∈ ψ.toFinset),
      c = (Φ (pre c hc)).toClause.filter fun l => decide (ρ l.1 = none) := fun c hc =>
    (Classical.choose_spec (hpre_ex c hc)).2
  have hbdry_ge : ∀ I ⊆ ψ.toFinset, 1 ≤ I.card → I.card ≤ r → I.card ≤ (uniqueBoundary I).card := by
    intro I hIsub hI1 hIr
    let J : Finset (Fin m) := I.attach.image fun c => pre c.val (hIsub c.property)
    have hpre_inj : Function.Injective (fun c : {c // c ∈ I} => pre c.val (hIsub c.property)) := by
      intro c₁ c₂ heq
      dsimp only at heq
      apply Subtype.ext
      rw [hpre_eq c₁.val (hIsub c₁.property), hpre_eq c₂.val (hIsub c₂.property), heq]
    have hJcard : J.card = I.card := by
      rw [Finset.card_image_of_injective _ hpre_inj, Finset.card_attach]
    have hJexp := hexp J (hJcard ▸ hI1) (hJcard ▸ hIr)
    rw [hJcard] at hJexp
    -- Every variable in `J` not fixed by `ρ` survives into `configVars I`.
    let Fset := J.biUnion fun i => (clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none
    have hJsub : (J.biUnion fun i => clauseVars (Φ i).toClause) ⊆ configVars I ∪ Fset := by
      intro v hv
      simp only [mem_biUnion, mem_union, configVars, Fset] at hv ⊢
      obtain ⟨i, hiJ, hvi⟩ := hv
      by_cases hρv : ρ v = none
      · left
        simp only [J, mem_image, mem_attach, true_and, Subtype.exists] at hiJ
        obtain ⟨c, hcI, rfl⟩ := hiJ
        refine ⟨c, hcI, ?_⟩
        rw [hpre_eq c (hIsub hcI)]
        simp only [clauseVars, Finset.mem_image, List.mem_toFinset] at hvi ⊢
        obtain ⟨l, hl, rfl⟩ := hvi
        exact ⟨l, List.mem_filter.mpr ⟨hl, by simp [hρv]⟩, rfl⟩
      · right
        exact ⟨i, hiJ, Finset.mem_filter.mpr ⟨hvi, hρv⟩⟩
    have hFcard : Fset.card ≤ (w / 4) * I.card := by
      calc Fset.card
          ≤ ∑ i ∈ J, ((clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ J, (w / 4) := Finset.sum_le_sum fun i _ => hgood i
        _ = (w / 4) * I.card := by rw [Finset.sum_const, hJcard, smul_eq_mul, mul_comm]
    have hvars_ge : (J.biUnion fun i => clauseVars (Φ i).toClause).card ≤
        (configVars I).card + (w / 4) * I.card := by
      calc (J.biUnion fun i => clauseVars (Φ i).toClause).card
          ≤ (configVars I ∪ Fset).card := Finset.card_le_card hJsub
        _ ≤ (configVars I).card + Fset.card := Finset.card_union_le _ _
        _ ≤ (configVars I).card + (w / 4) * I.card := Nat.add_le_add_left hFcard _
    have hcw : ∀ c ∈ I, (clauseVars c).card ≤ w := by
      intro c hc
      rw [hpre_eq c (hIsub hc)]
      calc (clauseVars ((Φ (pre c (hIsub hc))).toClause.filter _)).card
          ≤ Clause.width ((Φ (pre c (hIsub hc))).toClause.filter _) :=
            CNF.card_clauseVars_le_width _
        _ ≤ ((Φ (pre c (hIsub hc))).toClause.filter _).length := List.toFinset_card_le _
        _ ≤ (Φ (pre c (hIsub hc))).toClause.length := List.length_filter_le _ _
        _ = w := WClause.length_toClause _
    have hinc := CNF.two_mul_card_configVars_le hcw
    -- Combine expansion, restriction loss, and incidence double-counting.
    have hw4 : 4 * (w / 4) ≤ w := Nat.mul_div_le w 4
    zify [show 3 ≤ 2 * w by omega] at hJexp hvars_ge hinc hw4 hw
    nlinarith
  have hexp_ψ : ψ.IsBoundaryExpander r 1 1 := fun I hIsub hIr => by
    by_cases hI0 : I.card = 0
    · simp [hI0]
    · simpa using hbdry_ge I hIsub (by omega) hIr
  intro hwidth
  have hlb := CNF.width_lower_of_isBoundaryExpander (by omega) Nat.one_pos hexp_ψ hwidth
  omega

/-! ### Section 4: Headline SBI (2004) General (DAG-like) `Res(k)` Exponential Lower Bounds -/

private lemma restrictProb_or_le {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (P Q : (V → Fin (2 * M)) → Prop) :
    restrictProb M (fun ω => P ω ∨ Q ω) ≤ restrictProb M P + restrictProb M Q := by
  classical
  rw [restrictProb_eq_div, restrictProb_eq_div, restrictProb_eq_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ.filter fun ω => P ω ∨ Q ω) ⊆
      (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    exact hω
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma exists_not_of_restrictProb_lt_one {V : Type*} [Fintype V] [DecidableEq V] {M : ℕ}
    (hM : 1 ≤ M) {P : (V → Fin (2 * M)) → Prop} (hlt : restrictProb M P < 1) :
    ∃ ω : V → Fin (2 * M), ¬ P ω := by
  classical
  by_contra hall
  push Not at hall
  have hden : (0 : ℝ) < (2 * M : ℝ) ^ Fintype.card V := by positivity
  have h1 : restrictProb M P = 1 := by
    rw [restrictProb_eq_div]
    have hf : Finset.univ.filter P = Finset.univ := by
      ext ω; simp [hall ω]
    rw [hf, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat, div_self hden.ne']
  linarith

/-- **Parametric SBI (2004) general (DAG-like) `Res(k)` lower bound** on an expanding `w`-CNF:
whenever small `1 / M` random restrictions damage `Φ` with probability `< 1 / 2` and collapse
every `k`-DNF to decision-tree depth `sbiHeight M k b` with `max w (3 * sbiHeight M k b) ≤ r / 2`,
every `Res(k)` refutation of `toCNF Φ` has at least `2 ^ (b - 1)` lines. -/
theorem sbi_resK_size_lower_bound_of_expanding {k n w m r M b s : ℕ}
    (hw : 8 ≤ w) (hr : 2 ≤ r) (hM : 1 ≤ M) (hb : 1 ≤ b)
    (Φ : Fin m → WClause n w)
    (hexp : ∀ I : Finset (Fin m), 1 ≤ I.card → I.card ≤ r →
      (2 * w - 3) * I.card < 2 * (I.biUnion fun i => clauseVars (Φ i).toClause).card)
    (hdmg : (m : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ (w / 4) < 1 / 2)
    (hdepth : max w (3 * sbiHeight M k b) ≤ r / 2)
    (href : ResK.RefutableInSize k (toCNF Φ) s) :
    2 ^ (b - 1) ≤ s := by
  by_contra hlt_s
  push Not at hlt_s
  obtain ⟨ls, hpf, hbot, hlen⟩ := href
  let P₁ : (Fin n → Fin (2 * M)) → Prop := fun ω =>
    ∃ i : Fin m, w / 4 < ((clauseVars (Φ i).toClause).filter
      fun v => decodeCoord M (ω v) ≠ none).card
  let P₂ : (Fin n → Fin (2 * M)) → Prop := fun ω =>
    ∃ idx : Fin ls.length, ¬ HasShallowTree (ls[idx]) (decodeRestrict M ω) (sbiHeight M k b)
  have hP₁ : restrictProb M P₁ < 1 / 2 := by
    have hmono : restrictProb M P₁ ≤
        restrictProb M (fun ω => ∃ i : Fin m, w / 4 ≤ ((clauseVars (Φ i).toClause).filter
          fun v => decodeCoord M (ω v) ≠ none).card) :=
      restrictProb_mono fun ω ⟨i, hi⟩ => ⟨i, hi.le⟩
    exact (hmono.trans (restrictProb_clause_damaged_le hM Φ)).trans_lt hdmg
  have hP₂ : restrictProb M P₂ < 1 / 2 := by
    have h1 := restrictProb_exists_le (M := M) (fun (idx : Fin ls.length) ω =>
      ¬ HasShallowTree (ls[idx]) (decodeRestrict M ω) (sbiHeight M k b))
    have h2 : ∑ idx : Fin ls.length,
        restrictProb M (fun ω =>
          ¬ HasShallowTree (ls[idx]) (decodeRestrict M ω) (sbiHeight M k b)) ≤
        ∑ _idx : Fin ls.length, (1 / 2 : ℝ) ^ b := by
      refine Finset.sum_le_sum fun idx _ => ?_
      have htw := DNF.termWidth_le_iff.mp (hpf.termWidth_le ls[idx] (List.getElem_mem idx.isLt))
      let F' : DNF (Fin n) := ls[idx].map List.dedup
      have htw' : ∀ t' ∈ F', t'.length ≤ k := by
        intro t' ht'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        rw [← List.card_toFinset]
        exact htw t ht
      have heval_eq (σ : Fin n → Bool) : F'.eval σ = ls[idx].eval σ := by
        rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
        constructor
        · rintro ⟨t', ht', hev⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
          refine ⟨t, ht, (Term.eval_eq_true_iff σ t).mpr fun l hl => ?_⟩
          exact (Term.eval_eq_true_iff σ t.dedup).mp hev l (List.mem_dedup.mpr hl)
        · rintro ⟨t, ht, hev⟩
          refine ⟨t.dedup, List.mem_map.mpr ⟨t, ht, rfl⟩,
            (Term.eval_eq_true_iff σ t.dedup).mpr fun l hl => ?_⟩
          exact (Term.eval_eq_true_iff σ t).mp hev l (List.mem_dedup.mp hl)
      have htree_iff (ω : Fin n → Fin (2 * M)) :
          HasShallowTree ls[idx] (decodeRestrict M ω) (sbiHeight M k b) ↔
            HasShallowTree F' (decodeRestrict M ω) (sbiHeight M k b) :=
        exists_congr fun T => and_congr_right fun _ =>
          forall_congr' fun x => by dsimp only; rw [heval_eq]
      exact (restrictProb_mono fun ω hbad => mt (htree_iff ω).mpr hbad).trans
        (sbiSwitching_prob_le hM k b F' htw')
    have h3 : ∑ _idx : Fin ls.length, (1 / 2 : ℝ) ^ b < 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2s : 2 * ls.length < 2 ^ b := by
        have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
          have hb' : b = (b - 1) + 1 := by omega
          conv_lhs => rw [hb', pow_succ']
        omega
      have h2sR : (2 : ℝ) * (ls.length : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast h2s
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpow_pos]
      linarith
    exact (h1.trans h2).trans_lt h3
  have hPor : restrictProb M (fun ω => P₁ ω ∨ P₂ ω) < 1 :=
    (restrictProb_or_le P₁ P₂).trans_lt (by linarith)
  obtain ⟨ω, hω⟩ := exists_not_of_restrictProb_lt_one hM hPor
  rw [not_or] at hω
  obtain ⟨hnot₁, hnot₂⟩ := hω
  let ρ := decodeRestrict M ω
  have hgood : ∀ i : Fin m,
      ((clauseVars (Φ i).toClause).filter fun v => ρ v ≠ none).card ≤ w / 4 := by
    intro i
    by_contra hgt
    push Not at hgt
    exact hnot₁ ⟨i, hgt⟩
  have hno_width : ¬ ((toCNF Φ).restrictBy ρ).RefutableInWidth (r / 2) :=
    not_refutableInWidth_restrictBy_of_goodRestrict hw hr Φ hexp ρ hgood
  have hdt : ∀ F ∈ ls, ∃ T : DecisionTree (Fin n) Bool,
      T.depth ≤ sbiHeight M k b ∧ T.Computes (fun x => F.eval (ρ.fill x)) := by
    intro F hF
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hF
    by_contra hbad
    exact hnot₂ ⟨⟨idx, hidx⟩, hbad⟩
  have hcw : ∀ c ∈ (toCNF Φ).restrictBy ρ, c.width ≤ w := by
    intro c hc
    have hlen_c : c.length ≤ w := CNF.length_le_of_mem_restrictBy (fun d hd => by
      simp only [toCNF, List.mem_map, List.mem_finRange, true_and] at hd
      obtain ⟨i, rfl⟩ := hd
      exact (WClause.length_toClause _).le) c hc
    exact (List.toFinset_card_le c).trans hlen_c
  have hwidth_ref : ((toCNF Φ).restrictBy ρ).RefutableInWidth (max w (3 * sbiHeight M k b)) :=
    ResK.exists_refutableInWidth_restrictBy_of_decisionTree hpf hbot hcw hdt
  exact hno_width (hwidth_ref.mono hdepth)

private lemma floor_rpow_spec {n E : ℕ} (hE : 0 < E) :
    let x : ℝ := (n : ℝ) ^ (1 / (E : ℝ))
    let t : ℕ := Nat.floor x
    (t : ℝ) ≤ x ∧ x < (t + 1 : ℝ) ∧ x ^ E = (n : ℝ) ∧ t ^ E ≤ n ∧ n < (t + 1) ^ E := by
  have hE_posR : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  let x : ℝ := (n : ℝ) ^ (1 / (E : ℝ))
  have hx_nn : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  let t : ℕ := Nat.floor x
  have htx : (t : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (t + 1 : ℝ) := Nat.lt_floor_add_one x
  have hxE : x ^ E = (n : ℝ) := by
    simp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hE_posR.ne',
      Real.rpow_one]
  have htE_le : t ^ E ≤ n := by
    have hR : ((t ^ E : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_pow, ← hxE]
      exact pow_le_pow_left₀ (Nat.cast_nonneg t) htx E
    exact_mod_cast hR
  have hn_lt : n < (t + 1) ^ E := by
    have hR : (n : ℝ) < (((t + 1) ^ E : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← hxE]
      exact pow_lt_pow_left₀ hx_lt hx_nn (by omega)
    exact_mod_cast hR
  exact ⟨htx, hx_lt, hxE, htE_le, hn_lt⟩

/-- **Existential constant-`k` `w`-CNF exponential lower bound for general (DAG-like) `Res(k)`**
[Segerlind, Buss, and Impagliazzo, Theorem 1.2 and Section 7][SegerlindBussImpagliazzo2004]:
for every fixed `k ≥ 1`, letting `w = 16 * k * (k + 1)` and `E = 4 * k * (k + 1)`, for all
sufficiently large `n` there exists an unsatisfiable `w`-CNF `φ` on `Fin n` with `2 ^ w * n`
clauses of width `≤ w` such that every `Res(k)` refutation of `φ` has at least
`2 ^ (n ^ (1 / E) / 2)` lines (derived here via the deterministic covering-number switching height
`sbiHeight` rather than the high-probability `1 - o(1)` random `w`-CNF distribution of SBI). -/
theorem exists_unsat_wcnf_resK_size_ge {k : ℕ} (hk : 1 ≤ k) :
    let w := 16 * k * (k + 1)
    let E := 4 * k * (k + 1)
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n),
        ¬ φ.Satisfiable ∧
        φ.length = 2 ^ w * n ∧
        (∀ c ∈ φ, c.width ≤ w) ∧
        ∀ s : ℕ, ResK.RefutableInSize k φ s →
          (2 : ℝ) ^ ((n : ℝ) ^ (1 / (E : ℝ)) / 2) ≤ (s : ℝ) := by
  intro w E
  have hA_ge : 2 ≤ k * (k + 1) := by nlinarith
  have hE_eq : E = 4 * (k * (k + 1)) := by simp only [E]; ring
  have hw_eq : w = 4 * E := by simp only [w, E]; ring
  have hE_ge : 8 ≤ E := by omega
  have hw_ge : 32 ≤ w := by omega
  have hw4 : w / 4 = E := by rw [hw_eq, Nat.mul_div_cancel_left _ (by omega)]
  let D := expandDenom w
  have hD_pos : 1 ≤ D := by
    have hpos : 0 < D := by simp only [D, expandDenom]; positivity
    omega
  let Ch := (k + 1) ^ k * 2 ^ (k * (k + 1) / 2)
  let t₀ := max 3 (max (2 * 4 ^ w * 2 ^ E + 1) (2 * D * (w + 3 * Ch + 2)))
  refine ⟨t₀ ^ E, fun n hn => ?_⟩
  set x : ℝ := (n : ℝ) ^ (1 / (E : ℝ))
  set t : ℕ := Nat.floor x
  obtain ⟨_, hx_lt, _, htE_le_n, hn_lt_t1E⟩ := floor_rpow_spec (n := n) (E := E) (by omega)
  change x < (t + 1 : ℝ) at hx_lt
  change t ^ E ≤ n at htE_le_n
  change n < (t + 1) ^ E at hn_lt_t1E
  have ht0_le_t : t₀ ≤ t := by
    by_contra hlt
    push Not at hlt
    have h1 : (t + 1) ^ E ≤ t₀ ^ E := Nat.pow_le_pow_left (by omega) E
    omega
  have ht3 : 3 ≤ t := (le_max_left _ _).trans ht0_le_t
  have ht_dmg : 2 * 4 ^ w * 2 ^ E + 1 ≤ t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht0_le_t
  have ht_dep : 2 * D * (w + 3 * Ch + 2) ≤ t :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ht0_le_t
  have ht_le_tE : t ≤ t ^ E := Nat.le_self_pow (by omega : E ≠ 0) t
  have hwn : w ≤ n := by
    have : w ≤ 2 * D * (w + 3 * Ch + 2) := by nlinarith
    omega
  have hn3 : 3 ≤ n := by omega
  obtain ⟨Φ, hunsat, hexp⟩ := exists_unsat_expanding_wcnf (by omega : 8 ≤ w) hwn hn3
  refine ⟨toCNF Φ, hunsat, by simp [toCNF], fun c hc => ?_, fun s href => ?_⟩
  · simp only [toCNF, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨i, rfl⟩ := hc
    exact (List.toFinset_card_le _).trans (WClause.length_toClause _).le
  · let M := t ^ 2
    have hM1 : 1 ≤ M := by simp only [M]; nlinarith
    have hME : M ^ E = t ^ (2 * E) := by
      simp only [M, ← pow_mul]
    -- Check formula-damage bound `(2 ^ w * n) * 2 ^ w / M ^ (w / 4) < 1 / 2`.
    have hdmg : ((2 ^ w * n : ℕ) : ℝ) * (2 : ℝ) ^ w / (M : ℝ) ^ (w / 4) < 1 / 2 := by
      rw [hw4]
      have hM_pos : (0 : ℝ) < (M : ℝ) ^ E := by positivity
      rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
      have hnat : 2 * (2 ^ w * n * 2 ^ w) < M ^ E := by
        have h2w : 2 ^ w * n * 2 ^ w = 4 ^ w * n := by
          have : (2 ^ w) * (2 ^ w) = 4 ^ w := by rw [← mul_pow]; norm_num
          nlinarith
        rw [h2w, hME]
        have hn_ub : n < 2 ^ E * t ^ E := by
          calc n < (t + 1) ^ E := hn_lt_t1E
            _ ≤ (2 * t) ^ E := Nat.pow_le_pow_left (by omega) E
            _ = 2 ^ E * t ^ E := mul_pow 2 t E
        have h2E : t ^ (2 * E) = t ^ E * t ^ E := by rw [two_mul, pow_add]
        rw [h2E]
        have hleft : 2 * (4 ^ w * n) < (2 * 4 ^ w * 2 ^ E) * t ^ E := by
          have hpos : 0 < 2 * 4 ^ w := by positivity
          calc 2 * (4 ^ w * n) = (2 * 4 ^ w) * n := by ring
            _ < (2 * 4 ^ w) * (2 ^ E * t ^ E) := Nat.mul_lt_mul_of_pos_left hn_ub hpos
            _ = (2 * 4 ^ w * 2 ^ E) * t ^ E := by ring
        have hcoef : 2 * 4 ^ w * 2 ^ E ≤ t ^ E := (by omega : 2 * 4 ^ w * 2 ^ E ≤ t).trans ht_le_tE
        exact hleft.trans_le (Nat.mul_le_mul_right _ hcoef)
      have hnat' : 2 * (2 ^ w * n) * 2 ^ w < M ^ E := by linarith
      have hR : (2 : ℝ) * ((2 ^ w * n : ℕ) : ℝ) * (2 : ℝ) ^ w < (M : ℝ) ^ E := by
        exact_mod_cast hnat'
      linarith
    -- Check decision-tree depth bound `max w (3 * sbiHeight M k t) ≤ (n / D) / 2`.
    have hheight : sbiHeight M k t ≤ Ch * t ^ (k * (k + 1) + 1) := by
      have h1 := sbiHeight_le hM1 k t
      have h2div : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      have hMpow : (2 * M) ^ (k * (k + 1) / 2) = 2 ^ (k * (k + 1) / 2) * t ^ (k * (k + 1)) := by
        simp only [M, mul_pow, ← pow_mul, h2div]
      rw [hMpow] at h1
      calc sbiHeight M k t
          ≤ t * (k + 1) ^ k * (2 ^ (k * (k + 1) / 2) * t ^ (k * (k + 1))) := h1
        _ = Ch * t ^ (k * (k + 1) + 1) := by simp only [Ch, pow_succ']; ring
    have hdep_nat : 2 * D * (max w (3 * sbiHeight M k t) + 2) ≤ n := by
      let A := k * (k + 1)
      have hA_pow_pos : 1 ≤ t ^ (A + 1) := Nat.one_le_pow _ _ (by omega)
      have hmax_le : max w (3 * sbiHeight M k t) + 2 ≤ (w + 3 * Ch + 2) * t ^ (A + 1) := by
        have h1 : w ≤ w * t ^ (A + 1) := Nat.le_mul_of_pos_right w hA_pow_pos
        have h2 : 3 * sbiHeight M k t ≤ (3 * Ch) * t ^ (A + 1) := by
          have := Nat.mul_le_mul_left 3 hheight
          simpa [A, mul_assoc] using this
        have h3 : 2 ≤ 2 * t ^ (A + 1) := Nat.le_mul_of_pos_right 2 hA_pow_pos
        have hmax : max w (3 * sbiHeight M k t) ≤ w * t ^ (A + 1) + (3 * Ch) * t ^ (A + 1) :=
          max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))
        calc max w (3 * sbiHeight M k t) + 2
            ≤ w * t ^ (A + 1) + (3 * Ch) * t ^ (A + 1) + 2 * t ^ (A + 1) := Nat.add_le_add hmax h3
          _ = (w + 3 * Ch + 2) * t ^ (A + 1) := by ring
      have hexp_split : E = (3 * A - 1) + (A + 1) := by
        have hEA : E = 4 * A := hE_eq
        omega
      have h3A_ge : 1 ≤ 3 * A - 1 := by simp only [A]; omega
      have ht_le_t3A : t ≤ t ^ (3 * A - 1) := Nat.le_self_pow (by omega) t
      calc 2 * D * (max w (3 * sbiHeight M k t) + 2)
          ≤ 2 * D * ((w + 3 * Ch + 2) * t ^ (A + 1)) := Nat.mul_le_mul_left _ hmax_le
        _ = (2 * D * (w + 3 * Ch + 2)) * t ^ (A + 1) := by ring
        _ ≤ t * t ^ (A + 1) := Nat.mul_le_mul_right _ ht_dep
        _ ≤ t ^ (3 * A - 1) * t ^ (A + 1) := Nat.mul_le_mul_right _ ht_le_t3A
        _ = t ^ E := by rw [← pow_add, ← hexp_split]
        _ ≤ n := htE_le_n
    have hr_ge : 2 ≤ n / D := by
      have hpos_m : 0 < max w (3 * sbiHeight M k t) + 2 := by omega
      have : 2 * D ≤ n := (Nat.le_mul_of_pos_right (2 * D) hpos_m).trans hdep_nat
      exact (Nat.le_div_iff_mul_le hD_pos).mpr (by linarith)
    have hdepth : max w (3 * sbiHeight M k t) ≤ (n / D) / 2 := by
      have h1 : 2 * max w (3 * sbiHeight M k t) ≤ n / D := by
        rw [Nat.le_div_iff_mul_le hD_pos]
        nlinarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
    have hs_nat : 2 ^ (t - 1) ≤ s :=
      sbi_resK_size_lower_bound_of_expanding (by omega) hr_ge hM1 (by omega) Φ hexp hdmg hdepth
        href
    have hexp_le : x / 2 ≤ ((t - 1 : ℕ) : ℝ) := by
      have ht1 : (t + 1 : ℝ) / 2 ≤ ((t - 1 : ℕ) : ℝ) := by
        have hnat : t + 1 ≤ 2 * (t - 1) := by omega
        have hR : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR
        linarith
      linarith
    calc (2 : ℝ) ^ (x / 2)
        ≤ (2 : ℝ) ^ ((t - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ (t - 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (s : ℝ) := by exact_mod_cast hs_nat

/-- **Superpolynomial lower bound for general (DAG-like) `Res(k)`**: for every `k ≥ 1` and every
polynomial degree `d : ℕ`, for all sufficiently large `n` there is an unsatisfiable
`16 * k * (k + 1)`-CNF on `Fin n` with linear number of clauses that has no `Res(k)` refutation of
size `≤ n ^ d`. -/
theorem exists_unsat_wcnf_resK_superpolynomial {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    let w := 16 * k * (k + 1)
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ φ : CNF (Fin n),
        ¬ φ.Satisfiable ∧
        φ.length = 2 ^ w * n ∧
        (∀ c ∈ φ, c.width ≤ w) ∧
        ¬ ResK.RefutableInSize k φ (n ^ d) := by
  intro w
  let E := 4 * k * (k + 1)
  obtain ⟨n₁, hn₁⟩ := exists_unsat_wcnf_resK_size_ge hk
  have hE_pos : 0 < E := by simp only [E]; nlinarith
  have hlim : Filter.Tendsto (fun t : ℕ => ((t + 1 : ℝ) ^ (E * d)) / (2 : ℝ) ^ ((t : ℝ) / 2))
      Filter.atTop (nhds 0) := by
    have hbase : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt (E * d) hbase
    have hshift : Filter.Tendsto
        (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ (E * d) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (t + 1))
        Filter.atTop (nhds 0) := h0.comp (Filter.tendsto_add_atTop_nat 1)
    have hmul := hshift.const_mul ((2 : ℝ) ^ (1 / 2 : ℝ))
    simp only [mul_zero] at hmul
    refine hmul.congr fun t => ?_
    have hpos2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    rw [pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ hpos2]
    congr 1
    · push_cast; rfl
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max n₁ (t₁ ^ E), fun n hn => ?_⟩
  obtain ⟨φ, hunsat, hlen, hcw, hlb⟩ := hn₁ n ((le_max_left _ _).trans hn)
  refine ⟨φ, hunsat, hlen, hcw, fun href => ?_⟩
  have hbound := hlb (n ^ d) href
  set x : ℝ := (n : ℝ) ^ (1 / (E : ℝ))
  have hx_nn : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set t : ℕ := Nat.floor x
  obtain ⟨htx, hx_lt, hxE, _, hn_lt_t1E⟩ := floor_rpow_spec (n := n) (E := E) hE_pos
  change (t : ℝ) ≤ x at htx
  change x < (t + 1 : ℝ) at hx_lt
  change x ^ E = (n : ℝ) at hxE
  change n < (t + 1) ^ E at hn_lt_t1E
  have ht1_le : t₁ ≤ t := by
    by_contra hlt
    push Not at hlt
    have h2 : (t + 1) ^ E ≤ t₁ ^ E := Nat.pow_le_pow_left (by omega) E
    have h3 : t₁ ^ E ≤ n := (le_max_right _ _).trans hn
    omega
  have hlt1 := ht₁ t ht1_le
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((t : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_lt_one hden_pos] at hlt1
  have hnd_le : ((n ^ d : ℕ) : ℝ) ≤ (t + 1 : ℝ) ^ (E * d) := by
    rw [Nat.cast_pow, ← hxE, ← pow_mul]
    exact pow_le_pow_left₀ hx_nn hx_lt.le (E * d)
  have h2t_le : (2 : ℝ) ^ ((t : ℝ) / 2) ≤ (2 : ℝ) ^ (x / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

end SBI

end Cslib.Logic.PL
