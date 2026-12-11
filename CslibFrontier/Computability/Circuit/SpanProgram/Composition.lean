/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Tuple

/-!
# Monotone Span Program Composition

This module defines the `singleton`, `or`, and `and` combinators on `MonotoneSpanProgram` and
proves their row-count, matrix-action, and coalition-acceptance characterizations. It formalizes an
intermediate algebraic step after Karchmer and Wigderson (1993) and [BonehShoup2023] (Section
22.5.2) toward #5684, pending primary-source verification and `CslibFrontierResults/` registration
rather than claiming a finished cited endpoint.

## Scope

* Pure `MonotoneSpanProgram` combinators (`singleton`, `or`, `and`) over a field `F`: additive
  row-dimension identities (`P₁.rowDim i + P₂.rowDim i`), explicit column-vector `mulVec` block
  identities (`or_mulVec_inl`, `or_mulVec_inr`, `and_mulVec_inl`, `and_mulVec_inr`), exact
  acceptance equivalences (`singleton_accepts_iff`, `or_accepts_iff`, `and_accepts_iff`), and
  constructive recombination weight combinators (`recombWeights*`).
* Cryptographic `AccessStructure` / `linearShare` composition bridges live separately in
  `CslibFrontier/Crypto/Protocols/SecretSharing/Massey.lean` and
  `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`.
* No primary-source theorem, section, or page locators in Karchmer and Wigderson (1993) are
  claimed here, and no endpoint is registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.singleton`: `1`-row atomic span program accepting `p ∈ s`.
* `Cslib.Circuits.MonotoneSpanProgram.or`: OR-composition `P₁.or P₂` sharing coordinate `0` over
  disjoint auxiliary columns.
* `Cslib.Circuits.MonotoneSpanProgram.and`: AND-composition `P₁.and P₂` splitting coordinate `0`
  via column `1` over disjoint auxiliary columns.
* `Cslib.Circuits.MonotoneSpanProgram.recombWeightsSingleton`,
  `Cslib.Circuits.MonotoneSpanProgram.recombWeightsOrLeft`,
  `Cslib.Circuits.MonotoneSpanProgram.recombWeightsOrRight`,
  `Cslib.Circuits.MonotoneSpanProgram.recombWeightsAnd`: constructive row-weight combinators
  lifting recombination witnesses across `singleton`, `or`, and `and`.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.singleton_rowDim_self`,
  `Cslib.Circuits.MonotoneSpanProgram.singleton_rowDim_of_ne`: row counts of `singleton`.
* `Cslib.Circuits.MonotoneSpanProgram.singleton_accepts_iff`: `singleton F p` accepts `s` iff
  `p ∈ s`.
* `Cslib.Circuits.MonotoneSpanProgram.or_rowDim`,
  `Cslib.Circuits.MonotoneSpanProgram.or_matrix_inl`,
  `Cslib.Circuits.MonotoneSpanProgram.or_matrix_inr`,
  `Cslib.Circuits.MonotoneSpanProgram.or_mulVec_inl`,
  `Cslib.Circuits.MonotoneSpanProgram.or_mulVec_inr`: block structure of `P₁.or P₂`.
* `Cslib.Circuits.MonotoneSpanProgram.or_accepts_iff`: OR-composition acceptance equivalence
  (after Karchmer and Wigderson, 1993).
* `Cslib.Circuits.MonotoneSpanProgram.and_rowDim`,
  `Cslib.Circuits.MonotoneSpanProgram.and_matrix_inl`,
  `Cslib.Circuits.MonotoneSpanProgram.and_matrix_inr`,
  `Cslib.Circuits.MonotoneSpanProgram.and_mulVec_inl`,
  `Cslib.Circuits.MonotoneSpanProgram.and_mulVec_inr`: block structure of `P₁.and P₂`.
* `Cslib.Circuits.MonotoneSpanProgram.and_accepts_iff`: AND-composition acceptance equivalence
  (after Karchmer and Wigderson, 1993).
* `Cslib.Circuits.MonotoneSpanProgram.sum_vecMul_recombWeightsSingleton`,
  `Cslib.Circuits.MonotoneSpanProgram.sum_vecMul_recombWeightsOrLeft`,
  `Cslib.Circuits.MonotoneSpanProgram.sum_vecMul_recombWeightsOrRight`,
  `Cslib.Circuits.MonotoneSpanProgram.sum_vecMul_recombWeightsAnd`: target-vector correctness
  for the constructive recombination combinators.
* `Cslib.Circuits.MonotoneSpanProgram.sum_dotProduct_recombWeightsOrLeft`,
  `Cslib.Circuits.MonotoneSpanProgram.sum_dotProduct_recombWeightsOrRight`,
  `Cslib.Circuits.MonotoneSpanProgram.sum_dotProduct_recombWeightsAnd_eq_add`: block
  recombination dot-product decompositions.

## References

* M. Karchmer and A. Wigderson, *On Span Programs*, Proceedings of Structure in Complexity Theory,
  pp. 102–111, 1993.
* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 22.5.2.
-/

public section

namespace Cslib.Circuits.MonotoneSpanProgram

section Composition

variable {F Party : Type*}

/-- Atomic `1`-row monotone span program accepting coalitions containing `p`. -/
@[expose] def singleton (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p : Party) :
    MonotoneSpanProgram F Party where
  tailDim := 0
  rowDim i := if i = p then 1 else 0
  matrix _ _ _ := 1

@[simp]
theorem singleton_rowDim_self [One F] [DecidableEq Party] (p : Party) :
    (singleton F p).rowDim p = 1 := by
  simp [singleton]

@[simp]
theorem singleton_rowDim_of_ne [One F] [DecidableEq Party] {p i : Party} (h : i ≠ p) :
    (singleton F p).rowDim i = 0 := by
  simp [singleton, h]

section BinaryOps

variable [Field F]

/-- OR-composition `P₁.or P₂` of two monotone span programs (after Karchmer and Wigderson, 1993):
party `i` receives `P₁.rowDim i + P₂.rowDim i` rows, sharing target coordinate `0` and using
disjoint auxiliary columns `Fin (P₁.tailDim + P₂.tailDim)`. -/
@[expose] def or (P₁ P₂ : MonotoneSpanProgram F Party) : MonotoneSpanProgram F Party where
  tailDim := P₁.tailDim + P₂.tailDim
  rowDim i := P₁.rowDim i + P₂.rowDim i
  matrix i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ =>
        Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
          (Fin.append (Fin.tail (P₁.matrix i r₁)) 0)
    | Sum.inr r₂ =>
        Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i r₂)))

@[simp]
theorem or_rowDim (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) :
    (P₁.or P₂).rowDim i = P₁.rowDim i + P₂.rowDim i :=
  rfl

/-- Left row block of `P₁.or P₂`. -/
theorem or_matrix_inl (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (r₁ : Fin (P₁.rowDim i)) :
    (P₁.or P₂).matrix i (finSumFinEquiv (Sum.inl r₁)) =
      Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0) (Fin.append (Fin.tail (P₁.matrix i r₁)) 0) := by
  simp [or]

/-- Right row block of `P₁.or P₂`. -/
theorem or_matrix_inr (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (r₂ : Fin (P₂.rowDim i)) :
    (P₁.or P₂).matrix i (finSumFinEquiv (Sum.inr r₂)) =
      Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0) (Fin.append 0 (Fin.tail (P₂.matrix i r₂))) := by
  simp [or]

private theorem dotProduct_or_inl {m₁ m₂ : ℕ} (row : Fin (m₁ + 1) → F) (x : F)
    (v₁ : Fin m₁ → F) (v₂ : Fin m₂ → F) :
    Fin.cons (α := fun _ => F) (row 0) (Fin.append (Fin.tail row) 0) ⬝ᵥ
        Fin.cons (α := fun _ => F) x (Fin.append v₁ v₂) =
      row ⬝ᵥ Fin.cons (α := fun _ => F) x v₁ := by
  rw [dotProduct, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
  simp [Fin.tail]

private theorem dotProduct_or_inr {m₁ m₂ : ℕ} (row : Fin (m₂ + 1) → F) (x : F)
    (v₁ : Fin m₁ → F) (v₂ : Fin m₂ → F) :
    Fin.cons (α := fun _ => F) (row 0) (Fin.append 0 (Fin.tail row)) ⬝ᵥ
        Fin.cons (α := fun _ => F) x (Fin.append v₁ v₂) =
      row ⬝ᵥ Fin.cons (α := fun _ => F) x v₂ := by
  rw [dotProduct, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
  simp [Fin.tail]

/-- Matrix-vector action on the left block of `P₁.or P₂`. -/
theorem or_mulVec_inl (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (x : F)
    (v₁ : Fin P₁.tailDim → F) (v₂ : Fin P₂.tailDim → F) (r₁ : Fin (P₁.rowDim i)) :
    Matrix.mulVec ((P₁.or P₂).matrix i) (Fin.cons (α := fun _ => F) x (Fin.append v₁ v₂))
        (finSumFinEquiv (Sum.inl r₁)) =
      Matrix.mulVec (P₁.matrix i) (Fin.cons (α := fun _ => F) x v₁) r₁ := by
  change dotProduct ((P₁.or P₂).matrix i (finSumFinEquiv (Sum.inl r₁))) _ =
    dotProduct (P₁.matrix i r₁) _
  rw [or_matrix_inl]
  exact dotProduct_or_inl (P₁.matrix i r₁) x v₁ v₂

/-- Matrix-vector action on the right block of `P₁.or P₂`. -/
theorem or_mulVec_inr (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (x : F)
    (v₁ : Fin P₁.tailDim → F) (v₂ : Fin P₂.tailDim → F) (r₂ : Fin (P₂.rowDim i)) :
    Matrix.mulVec ((P₁.or P₂).matrix i) (Fin.cons (α := fun _ => F) x (Fin.append v₁ v₂))
        (finSumFinEquiv (Sum.inr r₂)) =
      Matrix.mulVec (P₂.matrix i) (Fin.cons (α := fun _ => F) x v₂) r₂ := by
  change dotProduct ((P₁.or P₂).matrix i (finSumFinEquiv (Sum.inr r₂))) _ =
    dotProduct (P₂.matrix i r₂) _
  rw [or_matrix_inr]
  exact dotProduct_or_inr (P₂.matrix i r₂) x v₁ v₂

private theorem eq_zero_of_inl_inr_eq_zero {m₁ m₂ : ℕ} (f : Fin (m₁ + m₂) → F)
    (hl : ∀ r₁, f (finSumFinEquiv (Sum.inl r₁)) = 0)
    (hr : ∀ r₂, f (finSumFinEquiv (Sum.inr r₂)) = 0) : f = 0 := by
  ext r
  rcases finSumFinEquiv.surjective r with ⟨r₁ | r₂, h⟩
  · simpa [← h] using hl r₁
  · simpa [← h] using hr r₂

/-- AND-composition `P₁.and P₂` of two monotone span programs (after Karchmer and Wigderson, 1993):
party `i` receives `P₁.rowDim i + P₂.rowDim i` rows, introducing one shared splitting column `1`
together with disjoint auxiliary columns `Fin (P₁.tailDim + P₂.tailDim)`. -/
@[expose] def and (P₁ P₂ : MonotoneSpanProgram F Party) : MonotoneSpanProgram F Party where
  tailDim := (P₁.tailDim + P₂.tailDim) + 1
  rowDim i := P₁.rowDim i + P₂.rowDim i
  matrix i r :=
    match finSumFinEquiv.symm r with
    | Sum.inl r₁ =>
        Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
          (Fin.cons (α := fun _ => F) (-P₁.matrix i r₁ 0)
            (Fin.append (Fin.tail (P₁.matrix i r₁)) 0))
    | Sum.inr r₂ =>
        Fin.cons (α := fun _ => F) 0
          (Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
            (Fin.append 0 (Fin.tail (P₂.matrix i r₂))))

@[simp]
theorem and_rowDim (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) :
    (P₁.and P₂).rowDim i = P₁.rowDim i + P₂.rowDim i :=
  rfl

/-- Left row block of `P₁.and P₂`. -/
theorem and_matrix_inl (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (r₁ : Fin (P₁.rowDim i)) :
    (P₁.and P₂).matrix i (finSumFinEquiv (Sum.inl r₁)) =
      Fin.cons (α := fun _ => F) (P₁.matrix i r₁ 0)
        (Fin.cons (α := fun _ => F) (-P₁.matrix i r₁ 0)
          (Fin.append (Fin.tail (P₁.matrix i r₁)) 0)) := by
  simp [and]

/-- Right row block of `P₁.and P₂`. -/
theorem and_matrix_inr (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party)
    (r₂ : Fin (P₂.rowDim i)) :
    (P₁.and P₂).matrix i (finSumFinEquiv (Sum.inr r₂)) =
      Fin.cons (α := fun _ => F) 0
        (Fin.cons (α := fun _ => F) (P₂.matrix i r₂ 0)
          (Fin.append 0 (Fin.tail (P₂.matrix i r₂)))) := by
  simp [and]

private theorem dotProduct_and_inl {m₁ m₂ : ℕ} (row : Fin (m₁ + 1) → F) (x rSplit : F)
    (v₁ : Fin m₁ → F) (v₂ : Fin m₂ → F) :
    Fin.cons (α := fun _ => F) (row 0)
          (Fin.cons (α := fun _ => F) (-row 0) (Fin.append (Fin.tail row) 0)) ⬝ᵥ
        Fin.cons (α := fun _ => F) x (Fin.cons (α := fun _ => F) rSplit (Fin.append v₁ v₂)) =
      row ⬝ᵥ Fin.cons (α := fun _ => F) (x - rSplit) v₁ := by
  rw [dotProduct, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_add]
  simp [Fin.tail, mul_add, mul_neg, sub_eq_add_neg, add_assoc]

private theorem dotProduct_and_inr {m₁ m₂ : ℕ} (row : Fin (m₂ + 1) → F) (x rSplit : F)
    (v₁ : Fin m₁ → F) (v₂ : Fin m₂ → F) :
    Fin.cons (α := fun _ => F) 0
          (Fin.cons (α := fun _ => F) (row 0) (Fin.append 0 (Fin.tail row))) ⬝ᵥ
        Fin.cons (α := fun _ => F) x (Fin.cons (α := fun _ => F) rSplit (Fin.append v₁ v₂)) =
      row ⬝ᵥ Fin.cons (α := fun _ => F) rSplit v₂ := by
  rw [dotProduct, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_add]
  simp [Fin.tail]

/-- Matrix-vector action on the left block of `P₁.and P₂`. -/
theorem and_mulVec_inl (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (x rSplit : F)
    (v₁ : Fin P₁.tailDim → F) (v₂ : Fin P₂.tailDim → F) (r₁ : Fin (P₁.rowDim i)) :
    Matrix.mulVec ((P₁.and P₂).matrix i)
        (Fin.cons (α := fun _ => F) x (Fin.cons (α := fun _ => F) rSplit (Fin.append v₁ v₂)))
        (finSumFinEquiv (Sum.inl r₁)) =
      Matrix.mulVec (P₁.matrix i) (Fin.cons (α := fun _ => F) (x - rSplit) v₁) r₁ := by
  change dotProduct ((P₁.and P₂).matrix i (finSumFinEquiv (Sum.inl r₁))) _ =
    dotProduct (P₁.matrix i r₁) _
  rw [and_matrix_inl]
  exact dotProduct_and_inl (P₁.matrix i r₁) x rSplit v₁ v₂

/-- Matrix-vector action on the right block of `P₁.and P₂`. -/
theorem and_mulVec_inr (P₁ P₂ : MonotoneSpanProgram F Party) (i : Party) (x rSplit : F)
    (v₁ : Fin P₁.tailDim → F) (v₂ : Fin P₂.tailDim → F) (r₂ : Fin (P₂.rowDim i)) :
    Matrix.mulVec ((P₁.and P₂).matrix i)
        (Fin.cons (α := fun _ => F) x (Fin.cons (α := fun _ => F) rSplit (Fin.append v₁ v₂)))
        (finSumFinEquiv (Sum.inr r₂)) =
      Matrix.mulVec (P₂.matrix i) (Fin.cons (α := fun _ => F) rSplit v₂) r₂ := by
  change dotProduct ((P₁.and P₂).matrix i (finSumFinEquiv (Sum.inr r₂))) _ =
    dotProduct (P₂.matrix i r₂) _
  rw [and_matrix_inr]
  exact dotProduct_and_inr (P₂.matrix i r₂) x rSplit v₁ v₂

end BinaryOps

section RecombinationCombinators

variable {F Party : Type*} [Field F]

/-- Explicit unit row-weight family for `singleton F p`. -/
@[expose] def recombWeightsSingleton (F : Type*) [One F] {Party : Type*} [DecidableEq Party]
    (p : Party) (s : Finset Party) (i : s) : Fin ((singleton F p).rowDim i.val) → F :=
  fun _ => 1

/-- Correctness of `recombWeightsSingleton` whenever `p ∈ s`. -/
theorem sum_vecMul_recombWeightsSingleton [DecidableEq Party] (p : Party) {s : Finset Party}
    (hp : p ∈ s) :
    ∑ i : s, Matrix.vecMul (recombWeightsSingleton F p s i) ((singleton F p).matrix i.val) =
      (singleton F p).target := by
  ext j
  have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
  subst hj
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same]
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · change (∑ _ : Fin ((singleton F p).rowDim p),
      recombWeightsSingleton F p s ⟨p, hp⟩ _ * 1) = 1
    simp [recombWeightsSingleton, singleton_rowDim_self]
  · intro i _ hne
    have hp' : i.val ≠ p := fun h => hne (Subtype.ext h)
    change (∑ _ : Fin ((singleton F p).rowDim i.val),
      recombWeightsSingleton F p s i _ * 1) = 0
    simp [singleton_rowDim_of_ne hp']
  · exact fun hnot => absurd (Finset.mem_univ _) hnot

/-- Pad a `P₁` row-weight family by `0` on the `P₂` block for `P₁.or P₂`. -/
@[expose] def recombWeightsOrLeft (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F) (i : s) :
    Fin ((P₁.or P₂).rowDim i.val) → F :=
  Fin.addCases (w₁ i) 0

/-- Pad a `P₂` row-weight family by `0` on the `P₁` block for `P₁.or P₂`. -/
@[expose] def recombWeightsOrRight (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F) (i : s) :
    Fin ((P₁.or P₂).rowDim i.val) → F :=
  Fin.addCases 0 (w₂ i)

/-- Combine `P₁` and `P₂` row-weight families into a row-weight family for `P₁.and P₂`. -/
@[expose] def recombWeightsAnd (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F) (i : s) :
    Fin ((P₁.and P₂).rowDim i.val) → F :=
  Fin.addCases (w₁ i) (w₂ i)

private theorem cons_append_zero_eq_single (m₁ m₂ : ℕ) :
    Fin.cons (α := fun _ => F) (1 : F) (Fin.append (0 : Fin m₁ → F) (0 : Fin m₂ → F)) =
      Pi.single (0 : Fin ((m₁ + m₂) + 1)) (1 : F) := by
  ext j
  induction j using Fin.cases with
  | zero => simp
  | succ j => refine Fin.addCases (fun _ => by simp) (fun _ => by simp) j

private theorem fin_tail_target (P : MonotoneSpanProgram F Party) : Fin.tail P.target = 0 := by
  ext j
  simp [target, Fin.tail]

private theorem sum_vecMul_block_split {m₁ m₂ : Party → ℕ} {n' : ℕ} {s : Finset Party}
    (M : (i : Party) → Matrix (Fin (m₁ i + m₂ i)) (Fin n') F)
    (w : (i : s) → Fin (m₁ i.val + m₂ i.val) → F)
    (w₁ : (i : s) → Fin (m₁ i.val) → F)
    (w₂ : (i : s) → Fin (m₂ i.val) → F)
    (hwl : ∀ i r₁, w i (Fin.castAdd (m₂ i.val) r₁) = w₁ i r₁)
    (hwr : ∀ i r₂, w i (Fin.natAdd (m₁ i.val) r₂) = w₂ i r₂)
    (j : Fin n') :
    (∑ i : s, Matrix.vecMul (w i) (M i.val)) j =
      (∑ i : s, ∑ r₁ : Fin (m₁ i.val), w₁ i r₁ * M i.val (finSumFinEquiv (Sum.inl r₁)) j) +
        (∑ i : s, ∑ r₂ : Fin (m₂ i.val), w₂ i r₂ * M i.val (finSumFinEquiv (Sum.inr r₂)) j) := by
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  have hterm : ∀ i : s,
      ∑ r : Fin (m₁ i.val + m₂ i.val), w i r * M i.val r j =
        (∑ r₁ : Fin (m₁ i.val), w₁ i r₁ * M i.val (finSumFinEquiv (Sum.inl r₁)) j) +
          (∑ r₂ : Fin (m₂ i.val), w₂ i r₂ * M i.val (finSumFinEquiv (Sum.inr r₂)) j) := fun i => by
    rw [Fin.sum_univ_add]
    simp only [hwl, hwr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  simp_rw [hterm, Finset.sum_add_distrib]

private theorem sum_vecMul_or_combine (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w : (i : s) → Fin ((P₁.or P₂).rowDim i.val) → F)
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (hwl : ∀ i r₁, w i (Fin.castAdd (P₂.rowDim i.val) r₁) = w₁ i r₁)
    (hwr : ∀ i r₂, w i (Fin.natAdd (P₁.rowDim i.val) r₂) = w₂ i r₂) :
    ∑ i : s, Matrix.vecMul (w i) ((P₁.or P₂).matrix i.val) =
      Fin.cons (α := fun _ => F)
        ((∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val)) 0 +
          (∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val)) 0)
        (Fin.append (Fin.tail (∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val)))
          (Fin.tail (∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val)))) := by
  ext j
  refine (sum_vecMul_block_split (m₁ := P₁.rowDim) (m₂ := P₂.rowDim)
    (P₁.or P₂).matrix w w₁ w₂ hwl hwr j).trans ?_
  simp_rw [or_matrix_inl, or_matrix_inr]
  revert j
  dsimp only [or]
  intro j
  induction j using Fin.cases with
  | zero => simp [Matrix.vecMul, dotProduct]
  | succ j =>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [Fin.tail, Matrix.vecMul, dotProduct]
    · simp [Fin.tail, Matrix.vecMul, dotProduct]

/-- Correctness of `recombWeightsOrLeft`: any valid `P₁` witness lifts to `P₁.or P₂`. -/
theorem sum_vecMul_recombWeightsOrLeft (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (hw₁ : ∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val) = P₁.target) :
    ∑ i : s, Matrix.vecMul (recombWeightsOrLeft P₁ P₂ w₁ i) ((P₁.or P₂).matrix i.val) =
      (P₁.or P₂).target := by
  have h := sum_vecMul_or_combine P₁ P₂ (recombWeightsOrLeft P₁ P₂ w₁) w₁ (fun _ => 0)
    (fun _ _ => by simp [recombWeightsOrLeft]) (fun _ _ => by simp [recombWeightsOrLeft])
  rw [hw₁, show ∑ i : s, Matrix.vecMul (0 : Fin (P₂.rowDim i.val) → F) (P₂.matrix i.val) = 0
      from by simp, fin_tail_target,
    show Fin.tail (0 : Fin (P₂.tailDim + 1) → F) = 0 from Matrix.tail_zero] at h
  refine h.trans ?_
  simp only [target, Pi.single_eq_same, Pi.zero_apply, add_zero]
  exact cons_append_zero_eq_single (F := F) P₁.tailDim P₂.tailDim

/-- Correctness of `recombWeightsOrRight`: any valid `P₂` witness lifts to `P₁.or P₂`. -/
theorem sum_vecMul_recombWeightsOrRight (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (hw₂ : ∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val) = P₂.target) :
    ∑ i : s, Matrix.vecMul (recombWeightsOrRight P₁ P₂ w₂ i) ((P₁.or P₂).matrix i.val) =
      (P₁.or P₂).target := by
  have h := sum_vecMul_or_combine P₁ P₂ (recombWeightsOrRight P₁ P₂ w₂) (fun _ => 0) w₂
    (fun _ _ => by simp [recombWeightsOrRight]) (fun _ _ => by simp [recombWeightsOrRight])
  rw [show ∑ i : s, Matrix.vecMul (0 : Fin (P₁.rowDim i.val) → F) (P₁.matrix i.val) = 0
      from by simp, hw₂, fin_tail_target,
    show Fin.tail (0 : Fin (P₁.tailDim + 1) → F) = 0 from Matrix.tail_zero] at h
  refine h.trans ?_
  simp only [target, Pi.single_eq_same, Pi.zero_apply, zero_add]
  exact cons_append_zero_eq_single (F := F) P₁.tailDim P₂.tailDim

/-- Correctness of `recombWeightsAnd`: valid `P₁` and `P₂` witnesses combine into a valid witness
for `P₁.and P₂`. -/
theorem sum_vecMul_recombWeightsAnd (P₁ P₂ : MonotoneSpanProgram F Party) {s : Finset Party}
    (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (hw₁ : ∑ i : s, Matrix.vecMul (w₁ i) (P₁.matrix i.val) = P₁.target)
    (hw₂ : ∑ i : s, Matrix.vecMul (w₂ i) (P₂.matrix i.val) = P₂.target) :
    ∑ i : s, Matrix.vecMul (recombWeightsAnd P₁ P₂ w₁ w₂ i) ((P₁.and P₂).matrix i.val) =
      (P₁.and P₂).target := by
  ext j
  refine (sum_vecMul_block_split (m₁ := P₁.rowDim) (m₂ := P₂.rowDim)
    (P₁.and P₂).matrix (recombWeightsAnd P₁ P₂ w₁ w₂) w₁ w₂
    (fun _ _ => by simp [recombWeightsAnd]) (fun _ _ => by simp [recombWeightsAnd]) j).trans ?_
  simp_rw [and_matrix_inl, and_matrix_inr]
  change (∑ i : s, ∑ r₁ : Fin (P₁.rowDim i.val),
        w₁ i r₁ * Fin.cons (α := fun _ => F) (P₁.matrix i.val r₁ 0)
          (Fin.cons (α := fun _ => F) (-P₁.matrix i.val r₁ 0)
            (Fin.append (Fin.tail (P₁.matrix i.val r₁)) 0)) j) +
      (∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.val),
        w₂ i r₂ * Fin.cons (α := fun _ => F) 0
          (Fin.cons (α := fun _ => F) (P₂.matrix i.val r₂ 0)
            (Fin.append 0 (Fin.tail (P₂.matrix i.val r₂)))) j) =
    Pi.single (M := fun _ => F) (0 : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1)) 1 j
  revert j
  intro (j : Fin (((P₁.tailDim + P₂.tailDim) + 1) + 1))
  induction j using Fin.cases with
  | zero =>
    have h0 := congrFun hw₁ 0
    simpa only [Fin.cons_zero, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_apply,
      Matrix.vecMul, dotProduct, target, Pi.single_eq_same] using h0
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      have h1 := congrFun hw₁ 0
      have h2 := congrFun hw₂ 0
      simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, target, Pi.single_eq_same] at h1 h2
      simp only [Fin.cons_succ, Fin.cons_zero, mul_neg, Finset.sum_neg_distrib, h1, h2,
        neg_add_cancel, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
    | succ j =>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · have hj₁ := congrFun hw₁ j₁.succ
        simpa only [Fin.cons_succ, Fin.append_left, Fin.tail, mul_zero, Finset.sum_const_zero,
          add_zero, Finset.sum_apply, Matrix.vecMul, dotProduct, target,
          Pi.single_eq_of_ne (Fin.succ_ne_zero _), Pi.zero_apply] using hj₁
      · have hj₂ := congrFun hw₂ j₂.succ
        simpa only [Fin.cons_succ, Fin.append_right, Fin.tail, mul_zero, Finset.sum_const_zero,
          zero_add, Finset.sum_apply, Matrix.vecMul, dotProduct, target,
          Pi.single_eq_of_ne (Fin.succ_ne_zero _), Pi.zero_apply] using hj₂

/-- The linear recombination induced by `recombWeightsOrLeft` matches the `P₁` block. -/
theorem sum_dotProduct_recombWeightsOrLeft (P₁ P₂ : MonotoneSpanProgram F Party)
    {s : Finset Party} (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (v : (i : s) → Fin ((P₁.or P₂).rowDim i.val) → F) :
    ∑ i : s, dotProduct (recombWeightsOrLeft P₁ P₂ w₁ i) (v i) =
      ∑ i : s, dotProduct (w₁ i) fun r₁ => v i (Fin.castAdd (P₂.rowDim i.val) r₁) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
  rw [Fin.sum_univ_add]
  simp [recombWeightsOrLeft, dotProduct]

/-- The linear recombination induced by `recombWeightsOrRight` matches the `P₂` block. -/
theorem sum_dotProduct_recombWeightsOrRight (P₁ P₂ : MonotoneSpanProgram F Party)
    {s : Finset Party} (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (v : (i : s) → Fin ((P₁.or P₂).rowDim i.val) → F) :
    ∑ i : s, dotProduct (recombWeightsOrRight P₁ P₂ w₂ i) (v i) =
      ∑ i : s, dotProduct (w₂ i) fun r₂ => v i (Fin.natAdd (P₁.rowDim i.val) r₂) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
  rw [Fin.sum_univ_add]
  simp [recombWeightsOrRight, dotProduct]

/-- The linear recombination induced by `recombWeightsAnd` sums the `P₁`-block and `P₂`-block
recombinations. -/
theorem sum_dotProduct_recombWeightsAnd_eq_add (P₁ P₂ : MonotoneSpanProgram F Party)
    {s : Finset Party} (w₁ : (i : s) → Fin (P₁.rowDim i.val) → F)
    (w₂ : (i : s) → Fin (P₂.rowDim i.val) → F)
    (v : (i : s) → Fin ((P₁.and P₂).rowDim i.val) → F) :
    ∑ i : s, dotProduct (recombWeightsAnd P₁ P₂ w₁ w₂ i) (v i) =
      (∑ i : s, dotProduct (w₁ i) fun r₁ => v i (Fin.castAdd (P₂.rowDim i.val) r₁)) +
        (∑ i : s, dotProduct (w₂ i) fun r₂ => v i (Fin.natAdd (P₁.rowDim i.val) r₂)) := by
  have hterm : ∀ i : s,
      dotProduct (recombWeightsAnd P₁ P₂ w₁ w₂ i) (v i) =
        dotProduct (w₁ i) (fun r₁ => v i (Fin.castAdd (P₂.rowDim i.val) r₁)) +
          dotProduct (w₂ i) (fun r₂ => v i (Fin.natAdd (P₁.rowDim i.val) r₂)) := fun i => by
    change ∑ r : Fin (P₁.rowDim i.val + P₂.rowDim i.val), _ = _
    rw [Fin.sum_univ_add]
    simp [recombWeightsAnd, dotProduct]
  simp_rw [hterm, Finset.sum_add_distrib]

end RecombinationCombinators

section AcceptanceCharacterization

/-- Acceptance of `singleton F p` holds iff `p ∈ s`. -/
@[simp]
theorem singleton_accepts_iff [Field F] [DecidableEq Party] (p : Party) (s : Finset Party) :
    (singleton F p).Accepts s ↔ p ∈ s := by
  constructor
  · intro hs
    by_contra hp
    refine not_accepts_of_exists_nullVector (singleton F p) (fun _ => 1) rfl (fun i hi => ?_) hs
    ext r
    have hne : i ≠ p := fun h => hp (h ▸ hi)
    exact False.elim (Nat.not_lt_zero r.val (by simpa [singleton, hne] using r.isLt))
  · intro hp
    exact (accepts_iff_exists_vecMul _ _).mpr
      ⟨recombWeightsSingleton F p s, sum_vecMul_recombWeightsSingleton p hp⟩

/-- OR-composition acceptance characterization (after Karchmer and Wigderson, 1993): `P₁.or P₂`
accepts coalition `s` iff `P₁` or `P₂` accepts `s`. -/
@[simp]
theorem or_accepts_iff [Field F] (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party) :
    (P₁.or P₂).Accepts s ↔ P₁.Accepts s ∨ P₂.Accepts s := by
  constructor
  · intro hs
    by_contra hnot
    rcases not_or.mp hnot with ⟨hs₁, hs₂⟩
    obtain ⟨v₁, hv10, hv1_null⟩ := P₁.exists_nullVector_of_not_accepts hs₁
    obtain ⟨v₂, hv20, hv2_null⟩ := P₂.exists_nullVector_of_not_accepts hs₂
    have hv1 : Fin.cons (α := fun _ => F) 1 (Fin.tail v₁) = v₁ :=
      hv10 ▸ Fin.cons_self_tail v₁
    have hv2 : Fin.cons (α := fun _ => F) 1 (Fin.tail v₂) = v₂ :=
      hv20 ▸ Fin.cons_self_tail v₂
    refine (P₁.or P₂).not_accepts_of_exists_nullVector
      (Fin.cons (α := fun _ => F) 1 (Fin.append (Fin.tail v₁) (Fin.tail v₂))) rfl
      (fun i hi => ?_) hs
    refine eq_zero_of_inl_inr_eq_zero _ (fun r₁ => ?_) (fun r₂ => ?_)
    · rw [or_mulVec_inl, hv1]
      exact congrFun (hv1_null i hi) r₁
    · rw [or_mulVec_inr, hv2]
      exact congrFun (hv2_null i hi) r₂
  · rintro (h₁ | h₂)
    · obtain ⟨w₁, hw₁⟩ := (P₁.accepts_iff_exists_vecMul s).mp h₁
      exact (accepts_iff_exists_vecMul _ _).mpr
        ⟨recombWeightsOrLeft P₁ P₂ w₁, sum_vecMul_recombWeightsOrLeft P₁ P₂ w₁ hw₁⟩
    · obtain ⟨w₂, hw₂⟩ := (P₂.accepts_iff_exists_vecMul s).mp h₂
      exact (accepts_iff_exists_vecMul _ _).mpr
        ⟨recombWeightsOrRight P₁ P₂ w₂, sum_vecMul_recombWeightsOrRight P₁ P₂ w₂ hw₂⟩

/-- AND-composition acceptance characterization (after Karchmer and Wigderson, 1993): `P₁.and P₂`
accepts coalition `s` iff both `P₁` and `P₂` accept `s`. -/
@[simp]
theorem and_accepts_iff [Field F] (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party) :
    (P₁.and P₂).Accepts s ↔ P₁.Accepts s ∧ P₂.Accepts s := by
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · by_contra hs₁
      obtain ⟨v₁, hv10, hv1_null⟩ := P₁.exists_nullVector_of_not_accepts hs₁
      have hv1 : Fin.cons (α := fun _ => F) 1 (Fin.tail v₁) = v₁ :=
        hv10 ▸ Fin.cons_self_tail v₁
      refine (P₁.and P₂).not_accepts_of_exists_nullVector
        (Fin.cons (α := fun _ => F) 1
          (Fin.cons (α := fun _ => F) 0 (Fin.append (Fin.tail v₁) 0))) rfl
        (fun i hi => ?_) hs
      refine eq_zero_of_inl_inr_eq_zero _ (fun r₁ => ?_) (fun r₂ => ?_)
      · rw [and_mulVec_inl, sub_zero, hv1]
        exact congrFun (hv1_null i hi) r₁
      · rw [and_mulVec_inr,
          show (Fin.cons (α := fun _ => F) (0 : F) (0 : Fin P₂.tailDim → F)) = 0 from
            Matrix.cons_zero_zero,
          Matrix.mulVec_zero, Pi.zero_apply]
    · by_contra hs₂
      obtain ⟨v₂, hv20, hv2_null⟩ := P₂.exists_nullVector_of_not_accepts hs₂
      have hv2 : Fin.cons (α := fun _ => F) 1 (Fin.tail v₂) = v₂ :=
        hv20 ▸ Fin.cons_self_tail v₂
      refine (P₁.and P₂).not_accepts_of_exists_nullVector
        (Fin.cons (α := fun _ => F) 1
          (Fin.cons (α := fun _ => F) 1 (Fin.append 0 (Fin.tail v₂)))) rfl
        (fun i hi => ?_) hs
      refine eq_zero_of_inl_inr_eq_zero _ (fun r₁ => ?_) (fun r₂ => ?_)
      · rw [and_mulVec_inl, sub_self,
          show (Fin.cons (α := fun _ => F) (0 : F) (0 : Fin P₁.tailDim → F)) = 0 from
            Matrix.cons_zero_zero,
          Matrix.mulVec_zero, Pi.zero_apply]
      · rw [and_mulVec_inr, hv2]
        exact congrFun (hv2_null i hi) r₂
  · rintro ⟨h₁, h₂⟩
    obtain ⟨w₁, hw₁⟩ := (P₁.accepts_iff_exists_vecMul s).mp h₁
    obtain ⟨w₂, hw₂⟩ := (P₂.accepts_iff_exists_vecMul s).mp h₂
    exact (accepts_iff_exists_vecMul _ _).mpr
      ⟨recombWeightsAnd P₁ P₂ w₁ w₂, sum_vecMul_recombWeightsAnd P₁ P₂ w₁ w₂ hw₁ hw₂⟩

end AcceptanceCharacterization

end Composition

end Cslib.Circuits.MonotoneSpanProgram
