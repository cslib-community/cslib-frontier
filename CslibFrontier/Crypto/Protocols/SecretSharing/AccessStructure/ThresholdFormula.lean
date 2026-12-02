/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Monotone Span Programs for Monotone Threshold Formulas

This module formalizes [BonehShoup2023], Theorem 22.16 (tracked in #5684): any valid monotone
threshold formula `φ` over `Party` (whose leaves are labeled by parties `p : Party` and whose
internal gates `threshold k args` satisfy `1 ≤ k ≤ args.length`, generalizing `n`-ary AND
`k = n` and `n`-ary OR `k = 1`) can be converted into a monotone span program
`P : MonotoneSpanProgram F Party` over any field `F` admitting enough distinct nonzero evaluation
points (`φ.maxFanin < Fintype.card F` when `F` is finite, any `F` when `Infinite F`, or an explicit
injective nonzero map `pts : Fin n → F` with `φ.maxFanin ≤ n`) such that:

* each party `p` holds `P.rowDim p = φ.leafCountOf p` rows, so the total row count equals
  `φ.leafCount` (`∑ p, P.rowDim p = φ.leafCount` when `[Fintype Party]`);
* the auxiliary randomness dimension satisfies `P.tailDim + 1 ≤ φ.leafCount`;
* `P.Accepts S ↔ φ.eval S = true` for every coalition `S : Finset Party`
  (`P.accessStructure = φ.accessStructure`);
* over finite fields with `φ.maxFanin < Fintype.card F`, instantiating Construction 22.2
  (`linearUniformAccessScheme`) yields a linear secret-sharing scheme realizing `φ.accessStructure`
  with total share dimension `φ.leafCount` and non-vacuous uniform privacy.

## Scope

* `[BonehShoup2023]` version 0.6 states Theorem 22.16 without proof; this module supplies a
  constructive proof via recursive Shamir/Vandermonde row substitution
  (`MonotoneSpanProgram.thresholdCompose` and `ThresholdFormula.toMonotoneSpanProgram`), reusing
  `Shamir.reconstruct_share_eq_secret` and `Shamir.interpCoeffs` for the two directions at each
  gate. Because no copy of `BonehShoup_0_6.pdf` is present in this offline environment, wording is
  not claimed to have been cross-checked word-for-word against the PDF.
* The gate-validity condition `ThresholdFormula.IsValid` (`1 ≤ k ≤ args.length` at every gate) is
  necessary for exact `MonotoneSpanProgram` realization: `k = 0` accepts `∅`, whereas every
  `MonotoneSpanProgram` rejects `∅` (`MonotoneSpanProgram.not_accepts_empty`), and `k > args.length`
  represents a constant-false gate whose row count in an empty program would be `0 ≠ leafCount`.
* As in `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Linear.lean`,
  `linearAccessScheme` and `linearUniformAccessScheme` define `reconstruct` noncomputably via
  `Classical.choose` and establish information-theoretic correctness and privacy without
  computational efficiency certificates (#5293). Over infinite fields, `translationInvariant` key
  sources are empty for `tailDim ≥ 1`, so only the MSP theorem is stated without a privacy claim.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula`: inductive monotone threshold formulas.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.IsValid`: validity (`1 ≤ k ≤ args.length`
  at every threshold gate).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.leafCount`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.leafCountOf`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.maxFanin`: leaf counts and maximum gate
  fan-in.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.eval`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accessStructure`: Boolean evaluation and
  monotone access structure.
* `Cslib.Circuits.MonotoneSpanProgram.ofParty`,
  `Cslib.Circuits.MonotoneSpanProgram.thresholdCompose`: single-party and `k`-of-`m` threshold MSP
  combinators.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toMonotoneSpanProgram`: recursive
  Vandermonde/Shamir row-substitution compiler.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.accepts_ofParty_iff`,
  `Cslib.Circuits.MonotoneSpanProgram.accepts_thresholdCompose_iff`: acceptance semantics of the
  leaf and `k`-of-`m` threshold MSP combinators.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.rowDim_toMonotoneSpanProgram`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.sum_rowDim_toMonotoneSpanProgram`,
  `ThresholdFormula.tailDim_toMonotoneSpanProgram_add_one_le`:
  exact per-party row count, total row count `φ.leafCount`, and column bound.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accepts_toMonotoneSpanProgram_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.accessStructure_toMonotoneSpanProgram`:
  exact acceptance and access-structure equivalence (`P.accessStructure = φ.accessStructure`).
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.exists_monotoneSpanProgram_of_lt_card`,
  `ThresholdFormula.exists_linearUniformAccessScheme_of_lt_card`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.exists_monotoneSpanProgram_of_infinite`:
  MSP and finite-field LSSS realizations ([BonehShoup2023], Theorem 22.16, tracked in #5684).

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Construction 22.2 (pp. 979–980) and Theorem 22.16.
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

open Cslib.Crypto.Protocols.SecretSharing

section Combinators

/-- Single-party monotone span program accepting coalitions containing `p`
([BonehShoup2023], Construction 22.2 / Theorem 22.16 leaf base case). Party `p` holds the single
`1 × 1` matrix `!![1]`, and every other party holds `0` rows. -/
@[expose] def ofParty (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p : Party) :
    MonotoneSpanProgram F Party where
  tailDim := 0
  rowDim q := if q = p then 1 else 0
  matrix _ _ _ := 1

@[simp]
theorem ofParty_rowDim (F : Type*) [One F] {Party : Type*} [DecidableEq Party] (p q : Party) :
    (ofParty F p).rowDim q = if q = p then 1 else 0 :=
  rfl

/-- `ofParty F p` accepts a coalition `S` iff `p ∈ S`. -/
theorem accepts_ofParty_iff {F Party : Type*} [Field F] [DecidableEq Party]
    (p : Party) (S : Finset Party) :
    (ofParty F p).Accepts S ↔ p ∈ S := by
  rw [accepts_iff_exists_vecMul]
  constructor
  · rintro ⟨w, hw⟩
    by_contra hp
    have hzero : (∑ i : S, w i ᵥ* (ofParty F p).matrix i.val) 0 = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.val ≠ p := fun h => hp (h ▸ i.property)
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun r _ => ?_
      exact False.elim (Nat.not_lt_zero r.val (by simpa [ofParty, hne] using r.isLt))
    rw [hw, target_zero] at hzero
    exact one_ne_zero hzero
  · intro hp
    refine ⟨fun _ _ => 1, ?_⟩
    ext c
    fin_cases c
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨p, hp⟩]
    · rw [Matrix.vecMul, dotProduct,
        Finset.sum_eq_single (⟨0, by simp [ofParty]⟩ : Fin ((ofParty F p).rowDim p))]
      · simp [ofParty]
      · intro r _ hne
        have hrlt : r.val < 1 := by simpa [ofParty] using r.isLt
        have hr0 : r.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro i _ hne
      have hval : i.val ≠ p := fun h => hne (Subtype.ext h)
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun r _ => ?_
      exact False.elim (Nat.not_lt_zero r.val (by simpa [ofParty, hval] using r.isLt))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- `k`-out-of-`m` Shamir/Vandermonde row-substitution combinator on monotone span programs
([BonehShoup2023], Theorem 22.16). Given evaluation points `pts : Fin m → F` and
child programs `sub : Fin m → MonotoneSpanProgram F Party`, each row `(a, b)` of `sub i` is
expanded to `(a, a * pts i, …, a * pts i ^ (k - 1), 0, …, b, …, 0)` with `b` placed in child
`i`'s disjoint auxiliary block. -/
@[expose] def thresholdCompose {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    MonotoneSpanProgram F Party where
  tailDim := (k - 1) + ∑ i : Fin m, (sub i).tailDim
  rowDim p := ∑ i : Fin m, (sub i).rowDim p
  matrix p r c :=
    (fun pr : (i : Fin m) × Fin ((sub i).rowDim p) =>
      Fin.cases
        ((sub pr.fst).matrix p pr.snd 0)
        (fun ct =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub pr.fst).matrix p pr.snd 0 * pts pr.fst ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = pr.fst then
                (sub pr.fst).matrix p pr.snd
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c) (finSigmaFinEquiv.symm r)

@[simp]
theorem thresholdCompose_tailDim {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    (thresholdCompose k pts sub).tailDim = (k - 1) + ∑ i : Fin m, (sub i).tailDim :=
  rfl

@[simp]
theorem thresholdCompose_rowDim {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) (p : Party) :
    (thresholdCompose k pts sub).rowDim p = ∑ i : Fin m, (sub i).rowDim p :=
  rfl

private noncomputable def composeRowEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) (p : Party) :
    ((i : Fin m) × Fin ((sub i).rowDim p)) ≃ Fin ((thresholdCompose k pts sub).rowDim p) :=
  finSigmaFinEquiv

private noncomputable def composeTailEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party) :
    (Fin (k - 1) ⊕ ((i : Fin m) × Fin ((sub i).tailDim))) ≃
      Fin (thresholdCompose k pts sub).tailDim :=
  (Equiv.sumCongr (Equiv.refl (Fin (k - 1))) finSigmaFinEquiv).trans finSumFinEquiv

private theorem thresholdCompose_matrix_composeRowEquiv {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p))
    (c : Fin (((k - 1) + ∑ x : Fin m, (sub x).tailDim) + 1)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩) c =
      Fin.cases (motive := fun _ => F)
        ((sub i).matrix p ri 0)
        (fun ct : Fin ((k - 1) + ∑ x : Fin m, (sub x).tailDim) =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub i).matrix p ri 0 * pts i ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = i then
                (sub i).matrix p ri
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c :=
  congrArg
    (fun pr : (x : Fin m) × Fin ((sub x).rowDim p) =>
      Fin.cases (motive := fun _ => F)
        ((sub pr.fst).matrix p pr.snd 0)
        (fun ct : Fin ((k - 1) + ∑ x : Fin m, (sub x).tailDim) =>
          match finSumFinEquiv.symm ct with
          | Sum.inl j => (sub pr.fst).matrix p pr.snd 0 * pts pr.fst ^ (j.val + 1)
          | Sum.inr cs =>
            (fun pc : (x : Fin m) × Fin ((sub x).tailDim) =>
              if h : pc.fst = pr.fst then
                (sub pr.fst).matrix p pr.snd
                  (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd))
              else 0) (finSigmaFinEquiv.symm cs))
        c)
    (Equiv.symm_apply_apply
      (finSigmaFinEquiv : ((x : Fin m) × Fin ((sub x).rowDim p)) ≃ _) ⟨i, ri⟩)

private theorem thresholdCompose_matrix_zero {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩) 0 =
      (sub i).matrix p ri 0 :=
  (thresholdCompose_matrix_composeRowEquiv k pts sub p i ri 0).trans Fin.cases_zero

private theorem thresholdCompose_matrix_succ_inl {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p)) (j : Fin (k - 1)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩)
        (Fin.succ (composeTailEquiv k pts sub (Sum.inl j))) =
      (sub i).matrix p ri 0 * pts i ^ (j.val + 1) := by
  refine (thresholdCompose_matrix_composeRowEquiv k pts sub p i ri
    (Fin.succ (finSumFinEquiv
      (Sum.inl j : Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim))))).trans ?_
  rw [Fin.cases_succ, Equiv.symm_apply_apply]

private theorem thresholdCompose_matrix_succ_inr {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (p : Party) (i : Fin m) (ri : Fin ((sub i).rowDim p))
    (i' : Fin m) (ci' : Fin ((sub i').tailDim)) :
    (thresholdCompose k pts sub).matrix p (composeRowEquiv k pts sub p ⟨i, ri⟩)
        (Fin.succ (composeTailEquiv k pts sub (Sum.inr ⟨i', ci'⟩))) =
      if h : i' = i then
        (sub i).matrix p ri
          (Fin.succ (Fin.cast (congrArg (fun x => (sub x).tailDim) h) ci'))
      else 0 := by
  refine (thresholdCompose_matrix_composeRowEquiv k pts sub p i ri
    (Fin.succ (finSumFinEquiv
      (Sum.inr (finSigmaFinEquiv (⟨i', ci'⟩ : (x : Fin m) × Fin ((sub x).tailDim))) :
        Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim))))).trans ?_
  rw [Fin.cases_succ, Equiv.symm_apply_apply]
  dsimp only []
  rw [Equiv.symm_apply_apply]

private noncomputable def packComposeVec {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F) :
    Fin ((thresholdCompose k pts sub).tailDim + 1) → F :=
  Fin.cases s₀ (fun ct =>
    match (composeTailEquiv k pts sub).symm ct with
    | Sum.inl j => g j
    | Sum.inr pc => t pc.fst pc.snd)

private theorem packComposeVec_zero {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F) :
    packComposeVec k pts sub s₀ g t 0 = s₀ :=
  rfl

private theorem packComposeVec_succ_inl {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F)
    (j : Fin (k - 1)) :
    packComposeVec k pts sub s₀ g t (Fin.succ (composeTailEquiv k pts sub (Sum.inl j))) = g j := by
  dsimp only [packComposeVec]
  rw [Fin.cases_succ, Equiv.symm_apply_apply]

private theorem packComposeVec_succ_inr {F Party : Type*} [Semiring F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin (k - 1) → F) (t : (i : Fin m) → Fin ((sub i).tailDim) → F)
    (i : Fin m) (ci : Fin ((sub i).tailDim)) :
    packComposeVec k pts sub s₀ g t
        (Fin.succ (composeTailEquiv k pts sub (Sum.inr ⟨i, ci⟩))) =
      t i ci := by
  dsimp only [packComposeVec]
  rw [Fin.cases_succ, Equiv.symm_apply_apply]

private theorem eval_tailPolynomial {F : Type*} [Field F] (n : ℕ) (g : Fin n → F) (x : F) :
    (Shamir.Polynomial.tailPolynomial n g).eval x = ∑ j : Fin n, g j * x ^ j.val := by
  classical
  let p := Shamir.Polynomial.tailPolynomial (F := F) n g
  have hsub : p.support ⊆ Finset.range n := by
    intro d hd
    rw [Polynomial.mem_support_iff] at hd
    rw [Finset.mem_range]
    by_contra hge
    have hlt : p.degree < (d : WithBot ℕ) :=
      (Shamir.Polynomial.tailPolynomial_degree_lt (F := F) n g).trans_le
        (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hge))
    exact hd (Polynomial.coeff_eq_zero_of_degree_lt hlt)
  rw [Polynomial.eval_eq_sum]
  change ∑ e ∈ p.support, p.coeff e * x ^ e = ∑ j : Fin n, g j * x ^ j.val
  rw [Finset.sum_subset hsub (fun e _ he => by
    rw [Polynomial.notMem_support_iff.mp he, zero_mul])]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Shamir.Polynomial.tailPolynomial_coeff]

private theorem share_eq_add_sum_pow {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (g : Shamir.Randomness params) (s₀ : F) (i : Fin m) :
    Shamir.share params g s₀ i =
      s₀ + ∑ j : Fin params.threshold, g j * params.point i ^ (j.val + 1) := by
  rw [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval, eval_tailPolynomial,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']
  ring

private theorem thresholdCompose_mulVec_packComposeVec {F Party : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (sub : Fin m → MonotoneSpanProgram F Party)
    (s₀ : F) (g : Fin params.threshold → F)
    (t : (i : Fin m) → Fin ((sub i).tailDim) → F) (p : Party) (i : Fin m)
    (ri : Fin ((sub i).rowDim p)) :
    ((thresholdCompose (params.threshold + 1) params.point sub).matrix p *ᵥ
        packComposeVec (params.threshold + 1) params.point sub s₀ g t)
        (composeRowEquiv (params.threshold + 1) params.point sub p ⟨i, ri⟩) =
      ((sub i).matrix p *ᵥ Fin.cons (Shamir.share params g s₀ i) (t i)) ri := by
  have hksub : params.threshold + 1 - 1 = params.threshold := Nat.add_sub_cancel _ 1
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [thresholdCompose_matrix_zero, packComposeVec_zero]
  have htail :
      (∑ ct : Fin (thresholdCompose (params.threshold + 1) params.point sub).tailDim,
          (thresholdCompose (params.threshold + 1) params.point sub).matrix p
              (composeRowEquiv (params.threshold + 1) params.point sub p ⟨i, ri⟩) ct.succ *
            packComposeVec (params.threshold + 1) params.point sub s₀ g t ct.succ) =
        (sub i).matrix p ri 0 *
          (∑ j : Fin params.threshold, g j * params.point i ^ (j.val + 1)) +
          ∑ ci : Fin ((sub i).tailDim), (sub i).matrix p ri ci.succ * t i ci := by
    rw [← Equiv.sum_comp (composeTailEquiv (params.threshold + 1) params.point sub)]
    rw [Fintype.sum_sum_type]
    congr 1
    · have hitem :
          ∀ j : Fin (params.threshold + 1 - 1),
            (thresholdCompose (params.threshold + 1) params.point sub).matrix p
                (composeRowEquiv (params.threshold + 1) params.point sub p ⟨i, ri⟩)
                (Fin.succ (composeTailEquiv (params.threshold + 1) params.point sub (Sum.inl j))) *
              packComposeVec (params.threshold + 1) params.point sub s₀ g t
                (Fin.succ (composeTailEquiv (params.threshold + 1) params.point sub (Sum.inl j))) =
              (sub i).matrix p ri 0 * (g j * params.point i ^ (j.val + 1)) := by
        intro j
        rw [thresholdCompose_matrix_succ_inl, packComposeVec_succ_inl]
        ring
      simp_rw [hitem, ← Finset.mul_sum]
      rfl
    · rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun ci _ => ?_
        rw [thresholdCompose_matrix_succ_inr, packComposeVec_succ_inr, dite_eq_left rfl]
        rfl
      · intro i' _ hne
        refine Finset.sum_eq_zero fun ci' _ => ?_
        rw [thresholdCompose_matrix_succ_inr, dite_eq_right hne, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
  rw [htail, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, share_eq_add_sum_pow]
  ring

private theorem sum_vecMul_thresholdCompose {F Party : Type*} [Field F] {m : ℕ}
    (k : ℕ) (pts : Fin m → F) (sub : Fin m → MonotoneSpanProgram F Party)
    (S : Finset Party) (u : (i : Fin m) → (p : S) → Fin ((sub i).rowDim p.val) → F) :
    (∑ p : S,
        (fun r =>
          u ((composeRowEquiv k pts sub p.val).symm r).fst p
            ((composeRowEquiv k pts sub p.val).symm r).snd) ᵥ*
          (thresholdCompose k pts sub).matrix p.val) =
      fun c =>
        Fin.cases
          (∑ i : Fin m, (∑ p : S, u i p ᵥ* (sub i).matrix p.val) 0)
          (fun ct =>
            match (composeTailEquiv k pts sub).symm ct with
            | Sum.inl j => ∑ i : Fin m, (∑ p : S, u i p ᵥ* (sub i).matrix p.val) 0 *
                pts i ^ (j.val + 1)
            | Sum.inr pc =>
              (∑ p : S, u pc.fst p ᵥ* (sub pc.fst).matrix p.val) pc.snd.succ)
          c := by
  ext c
  rw [Finset.sum_apply]
  have hrhs :
      ∀ (i : Fin m) (p : S),
        (∑ r : Fin ((sub i).rowDim p.val),
          u i p r *
            (thresholdCompose k pts sub).matrix p.val
              (composeRowEquiv k pts sub p.val ⟨i, r⟩) c) =
          Fin.cases
            ((u i p ᵥ* (sub i).matrix p.val) 0)
            (fun ct =>
              match (composeTailEquiv k pts sub).symm ct with
              | Sum.inl j => (u i p ᵥ* (sub i).matrix p.val) 0 * pts i ^ (j.val + 1)
              | Sum.inr pc =>
                if h : pc.fst = i then
                  (u i p ᵥ* (sub i).matrix p.val)
                    (Fin.cast (congrArg (fun x => (sub x).tailDim) h) pc.snd).succ
                else 0)
            c := by
    intro i p
    induction c using Fin.cases with
    | zero =>
      simp_rw [thresholdCompose_matrix_zero, Fin.cases_zero]
      rfl
    | succ ct =>
      simp only [Fin.cases_succ]
      rcases hct : (composeTailEquiv k pts sub).symm ct with j | ⟨i', ci'⟩
      · have hct' : ct = composeTailEquiv k pts sub (Sum.inl j) :=
          (Equiv.symm_apply_eq _).mp hct
        subst hct'
        simp_rw [thresholdCompose_matrix_succ_inl, ← mul_assoc, ← Finset.sum_mul]
        rfl
      · have hct' : ct = composeTailEquiv k pts sub (Sum.inr ⟨i', ci'⟩) :=
          (Equiv.symm_apply_eq _).mp hct
        subst hct'
        simp_rw [thresholdCompose_matrix_succ_inr]
        split_ifs with h
        · rfl
        · simp
  have hrew :
      ∀ p : S,
        ((fun r =>
            u ((composeRowEquiv k pts sub p.val).symm r).fst p
              ((composeRowEquiv k pts sub p.val).symm r).snd) ᵥ*
            (thresholdCompose k pts sub).matrix p.val) c =
          ∑ i : Fin m, ∑ r : Fin ((sub i).rowDim p.val),
            u i p r * (thresholdCompose k pts sub).matrix p.val
              (composeRowEquiv k pts sub p.val ⟨i, r⟩) c := by
    intro p
    rw [Matrix.vecMul, dotProduct, ← Equiv.sum_comp (composeRowEquiv k pts sub p.val)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    have hpr : u ((composeRowEquiv k pts sub p.val).symm
        (composeRowEquiv k pts sub p.val ⟨i, r⟩)).fst p
          ((composeRowEquiv k pts sub p.val).symm
            (composeRowEquiv k pts sub p.val ⟨i, r⟩)).snd = u i p r :=
      congrArg (fun pr : (x : Fin m) × Fin ((sub x).rowDim p.val) => u pr.fst p pr.snd)
        (Equiv.symm_apply_apply _ _)
    rw [hpr]
  simp_rw [hrew, hrhs]
  rw [Finset.sum_comm]
  induction c using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]
  | succ ct =>
    simp only [Fin.cases_succ]
    rcases hct : (composeTailEquiv k pts sub).symm ct with j | ⟨i', ci'⟩
    · simp only []
      simp_rw [← Finset.sum_mul, Finset.sum_apply]
    · simp only []
      rw [Finset.sum_eq_single i']
      · simp only [↓reduceDIte, Fin.cast_refl, Finset.sum_apply]; rfl
      · intro i _ hne
        have hne' : i' ≠ i := hne.symm
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_univ i') hmem

private theorem sum_dite_univ_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid α]
    (K : Finset ι) (f : K → α) :
    (∑ i : ι, if hi : i ∈ K then f ⟨i, hi⟩ else 0) = ∑ i : K, f i := by
  have h1 :
      (∑ i : ι, if hi : i ∈ K then f ⟨i, hi⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (· ∈ K), if hi : i ∈ K then f ⟨i, hi⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rw [h1, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← Finset.sum_coe_sort K (fun i => if hi : i ∈ K then f ⟨i, hi⟩ else 0)]
  refine Finset.sum_congr rfl fun i _ => dite_eq_left i.property

/-- Exact acceptance characterization of `thresholdCompose` when `1 ≤ k ≤ m` and `pts` are
distinct and nonzero: `thresholdCompose k pts sub` accepts `S` iff at least `k` child programs
`sub i` accept `S`. -/
theorem accepts_thresholdCompose_iff {F Party : Type*} [Field F] {m : ℕ}
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {pts : Fin m → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (sub : Fin m → MonotoneSpanProgram F Party) (S : Finset Party) :
    open Classical in
    (thresholdCompose k pts sub).Accepts S ↔
      k ≤ (Finset.univ.filter fun i : Fin m => (sub i).Accepts S).card := by
  classical
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
  have hk : k = t + 1 := ht
  subst hk
  let params : Shamir.Params F (Fin m) :=
    { threshold := t
      threshold_lt_card := by simpa [Fintype.card_fin] using hkm
      point := pts
      point_injective := hpts_inj
      point_nonzero := hpts_nz }
  let accSet : Finset (Fin m) := Finset.univ.filter fun i : Fin m => (sub i).Accepts S
  constructor
  · intro hacc
    by_contra hlt
    have hle : accSet.card ≤ params.threshold := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    let g : Fin params.threshold → F := Shamir.interpCoeffs params accSet hle 1 0
    have hnull : ∀ i : Fin m, ¬ (sub i).Accepts S →
        ∃ v : Fin ((sub i).tailDim + 1) → F, v 0 = 1 ∧ ∀ p ∈ S, (sub i).matrix p *ᵥ v = 0 :=
      fun i hi => (sub i).exists_nullVector_of_not_accepts hi
    let tVec : (i : Fin m) → Fin ((sub i).tailDim) → F := fun i =>
      if hi : (sub i).Accepts S then 0
      else Shamir.share params g 1 i • Fin.tail (Classical.choose (hnull i hi))
    let vAll := packComposeVec (t + 1) pts sub 1 g tVec
    have hv0 : vAll 0 = 1 := packComposeVec_zero _ _ _ _ _ _
    have hv_null : ∀ p ∈ S, (thresholdCompose (t + 1) pts sub).matrix p *ᵥ vAll = 0 := by
      intro p hp
      funext r
      obtain ⟨⟨i, ri⟩, rfl⟩ := (composeRowEquiv (t + 1) pts sub p).surjective r
      change ((thresholdCompose (params.threshold + 1) params.point sub).matrix p *ᵥ
          packComposeVec (params.threshold + 1) params.point sub 1 g tVec)
          (composeRowEquiv (params.threshold + 1) params.point sub p ⟨i, ri⟩) = 0
      rw [thresholdCompose_mulVec_packComposeVec]
      by_cases hi : (sub i).Accepts S
      · have hiA : i ∈ accSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hzero : Shamir.share params g 1 i = 0 :=
          Shamir.share_interpCoeffs params accSet hle 1 0 ⟨i, hiA⟩
        have ht0 : tVec i = 0 := dite_eq_left hi
        have hcons0 : Fin.cons (α := fun _ => F) (Shamir.share params g 1 i) (tVec i) = 0 := by
          rw [hzero, ht0]
          ext c
          refine Fin.cases rfl (fun _ => rfl) c
        rw [hcons0, Matrix.mulVec_zero, Pi.zero_apply]
      · have hspec := Classical.choose_spec (hnull i hi)
        have ht : tVec i = Shamir.share params g 1 i • Fin.tail (Classical.choose (hnull i hi)) :=
          dite_eq_right hi
        have hcons :
            Fin.cons (α := fun _ => F) (Shamir.share params g 1 i) (tVec i) =
              Shamir.share params g 1 i • Classical.choose (hnull i hi) := by
          rw [ht]
          ext c
          refine Fin.cases ?_ (fun j => ?_) c
          · simp [hspec.left]
          · simp [Fin.tail]
        rw [hcons, Matrix.mulVec_smul, hspec.right p hp, smul_zero, Pi.zero_apply]
    exact not_accepts_of_exists_nullVector (thresholdCompose (t + 1) pts sub) vAll hv0 hv_null hacc
  · intro hcard
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcard
    have hKauth : Shamir.authorized params K := by
      change params.threshold + 1 ≤ K.card
      simp only [params, hKcard, le_refl]
    let lam : K → F :=
      fun i => Shamir.Polynomial.lagrangeWeightAtZero (fun x : K => params.point x.val) i
    have hlam0 : ∑ i : K, lam i = 1 := by
      have hrec := Shamir.reconstruct_share_eq_secret params (0 : Shamir.Randomness params) 1 hKauth
      rw [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hrec
      simpa only [Shamir.share_zero_randomness, one_mul] using hrec
    have hlamPow : ∀ j : Fin params.threshold, ∑ i : K, lam i * pts i.val ^ (j.val + 1) = 0 := by
      intro j
      have hrec := Shamir.reconstruct_share_eq_secret params (Pi.single j (1 : F)) 0 hKauth
      rw [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hrec
      have hterm :
          ∀ i : K,
            Shamir.share params (Pi.single j (1 : F)) 0 i.val * lam i =
              lam i * pts i.val ^ (j.val + 1) := by
        intro i
        rw [share_eq_add_sum_pow params (Pi.single j (1 : F)) 0 i.val, zero_add,
          Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, one_mul, mul_comm]
        · intro j' _ hj'
          rw [Pi.single_eq_of_ne hj', zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      calc
        ∑ i : K, lam i * pts i.val ^ (j.val + 1)
            = ∑ i : K, Shamir.share params (Pi.single j (1 : F)) 0 i.val * lam i :=
              Finset.sum_congr rfl fun i _ => (hterm i).symm
        _ = 0 := hrec
    have hexW : ∀ i ∈ accSet, ∃ w : (p : S) → Fin ((sub i).rowDim p.val) → F,
        ∑ p : S, w p ᵥ* (sub i).matrix p.val = (sub i).target :=
      fun i hi => ((sub i).accepts_iff_exists_vecMul S).mp (Finset.mem_filter.mp hi).right
    let u : (i : Fin m) → (p : S) → Fin ((sub i).rowDim p.val) → F := fun i p =>
      if hi : i ∈ K then
        lam ⟨i, hi⟩ • Classical.choose (hexW i (hKsub hi)) p
      else 0
    rw [accepts_iff_exists_vecMul]
    refine ⟨fun p r =>
        u ((composeRowEquiv (t + 1) pts sub p.val).symm r).fst p
          ((composeRowEquiv (t + 1) pts sub p.val).symm r).snd, ?_⟩
    dsimp only
    rw [sum_vecMul_thresholdCompose]
    have hrow :
        ∀ i : Fin m,
          (∑ p : S, u i p ᵥ* (sub i).matrix p.val) =
            if hi : i ∈ K then lam ⟨i, hi⟩ • (sub i).target else 0 := by
      intro i
      by_cases hi : i ∈ K
      · have hspec := Classical.choose_spec (hexW i (hKsub hi))
        simp_rw [u, dite_eq_left hi, Matrix.smul_vecMul]
        rw [← Finset.smul_sum, hspec]
      · simp_rw [u, dite_eq_right hi, Matrix.zero_vecMul, Finset.sum_const_zero]
    ext c
    induction c using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero, target_zero]
      simp_rw [hrow]
      trans ∑ i : Fin m, if hi : i ∈ K then lam ⟨i, hi⟩ else 0
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [target_zero]
      · rw [sum_dite_univ_eq K lam]
        exact hlam0
    | succ ct =>
      simp only [Fin.cases_succ, target, Pi.single_eq_of_ne (Fin.succ_ne_zero ct)]
      cases hct : (composeTailEquiv (t + 1) pts sub).symm ct with
      | inl j =>
        simp only []
        simp_rw [hrow]
        have hlt : j.val < params.threshold := Nat.lt_of_lt_of_le j.isLt (by simp [params])
        let j' : Fin params.threshold := ⟨j.val, hlt⟩
        have hsumK :
            (∑ i : Fin m, (if hi : i ∈ K then lam ⟨i, hi⟩ • (sub i).target else 0) 0 *
                pts i ^ (j.val + 1)) =
              ∑ i : K, lam i * pts i.val ^ (j'.val + 1) := by
          have hitem :
              ∀ i : Fin m,
                (if hi : i ∈ K then lam ⟨i, hi⟩ • (sub i).target else 0) 0 *
                    pts i ^ (j.val + 1) =
                  if hi : i ∈ K then lam ⟨i, hi⟩ * pts i ^ (j'.val + 1) else 0 := by
            intro i
            split_ifs <;> simp [target_zero, j']
          simp_rw [hitem]
          exact sum_dite_univ_eq K (fun i => lam i * pts i.val ^ (j'.val + 1))
        rw [hsumK, hlamPow j']
      | inr pc =>
        simp only []
        rw [hrow]
        split_ifs with hi
        · simp [target]
        · simp

end Combinators

end Cslib.Circuits.MonotoneSpanProgram

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits
open Cslib.Circuits.MonotoneSpanProgram

universe u v

/-- A monotone threshold formula over `Party` ([BonehShoup2023], Theorem 22.16):
leaves are labeled by parties `p : Party`, and internal nodes `threshold k args` compute the
`k`-out-of-`args.length` threshold function on their child subformulas (generalizing `n`-ary AND
`k = args.length` and `n`-ary OR `k = 1`). -/
inductive ThresholdFormula (Party : Type*) : Type _ where
  /-- A leaf labeled by party `p`. -/
  | leaf (p : Party)
  /-- A `k`-out-of-`args.length` threshold gate over child formulas `args`. -/
  | threshold (k : ℕ) (args : List (ThresholdFormula Party))

namespace ThresholdFormula

section Operations

variable {Party : Type*}

/-- Strong structural induction principle on `ThresholdFormula Party` resolving the nested
`List (ThresholdFormula Party)` recursion once for all theorems. -/
@[elab_as_elim]
theorem recOn' {P : ThresholdFormula Party → Prop} (φ : ThresholdFormula Party)
    (leaf : ∀ p, P (.leaf p))
    (threshold : ∀ k args, (∀ c ∈ args, P c) → P (.threshold k args)) : P φ :=
  match φ with
  | .leaf p => leaf p
  | .threshold k args => threshold k args fun c _ => recOn' c leaf threshold
termination_by sizeOf φ

mutual

/-- Boolean validity checker: every threshold gate satisfies `1 ≤ k ≤ args.length`. -/
@[expose] def isValidBool : ThresholdFormula Party → Bool
  | .leaf _ => true
  | .threshold k args => decide (1 ≤ k ∧ k ≤ args.length) && isValidList args

/-- Helper checking `isValidBool` across a list of child formulas. -/
@[expose] def isValidList : List (ThresholdFormula Party) → Bool
  | [] => true
  | c :: cs => c.isValidBool && isValidList cs

end

theorem isValidList_eq_true_iff (args : List (ThresholdFormula Party)) :
    isValidList args = true ↔ ∀ c ∈ args, c.isValidBool = true := by
  induction args with
  | nil => simp [isValidList]
  | cons c cs ih =>
    simp [isValidList, Bool.and_eq_true, ih]

/-- Every threshold gate satisfies `1 ≤ k ≤ args.length`. Necessary for exact `MonotoneSpanProgram`
realization since `k = 0` accepts `∅`, whereas every `MonotoneSpanProgram` rejects `∅`
(`MonotoneSpanProgram.not_accepts_empty`), and `k > m` yields constant `false`. -/
@[expose] def IsValid (φ : ThresholdFormula Party) : Prop :=
  φ.isValidBool = true

theorem isValid_threshold_iff (k : ℕ) (args : List (ThresholdFormula Party)) :
    (threshold k args).IsValid ↔ 1 ≤ k ∧ k ≤ args.length ∧ ∀ c ∈ args, c.IsValid := by
  simp [IsValid, isValidBool, Bool.and_eq_true, isValidList_eq_true_iff, and_assoc]

/-- A leaf formula is always valid. -/
theorem isValid_leaf (p : Party) : (leaf p).IsValid :=
  rfl

instance decidableIsValid (φ : ThresholdFormula Party) : Decidable φ.IsValid :=
  inferInstanceAs (Decidable (φ.isValidBool = true))

mutual

/-- Total number of leaves in `φ` ([BonehShoup2023], Theorem 22.16 formula size). -/
@[expose] def leafCount : ThresholdFormula Party → ℕ
  | .leaf _ => 1
  | .threshold _ args => leafCountList args

/-- Helper summing `leafCount` across a list of child formulas. -/
@[expose] def leafCountList : List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => c.leafCount + leafCountList cs

end

theorem leafCountList_eq_sum (args : List (ThresholdFormula Party)) :
    leafCountList args = (args.map leafCount).sum := by
  induction args with
  | nil => rfl
  | cons c cs ih => simp [leafCountList, ih]

@[simp]
theorem leafCount_leaf (p : Party) : (leaf p).leafCount = 1 :=
  rfl

@[simp]
theorem leafCount_threshold (k : ℕ) (args : List (ThresholdFormula Party)) :
    (threshold k args).leafCount = (args.map leafCount).sum :=
  leafCountList_eq_sum args

theorem one_le_leafCount {φ : ThresholdFormula Party} (hφ : φ.IsValid) : 1 ≤ φ.leafCount := by
  induction φ using ThresholdFormula.recOn' with
  | leaf p => simp
  | threshold k args ih =>
    rw [isValid_threshold_iff] at hφ
    cases args with
    | nil =>
      simp at hφ
      omega
    | cons c cs =>
      have hc := ih c (by simp) (hφ.right.right c (by simp))
      simp only [leafCount_threshold, List.map_cons, List.sum_cons]
      omega

mutual

/-- Number of leaves labeled by party `p` in `φ`. -/
@[expose] def leafCountOf [DecidableEq Party] (p : Party) : ThresholdFormula Party → ℕ
  | .leaf q => if q = p then 1 else 0
  | .threshold _ args => leafCountOfList p args

/-- Helper summing `leafCountOf p` across child formulas. -/
@[expose] def leafCountOfList [DecidableEq Party] (p : Party) :
    List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => c.leafCountOf p + leafCountOfList p cs

end

theorem leafCountOfList_eq_sum [DecidableEq Party] (p : Party)
    (args : List (ThresholdFormula Party)) :
    leafCountOfList p args = (args.map (leafCountOf p)).sum := by
  induction args with
  | nil => rfl
  | cons c cs ih => simp [leafCountOfList, ih]

@[simp]
theorem leafCountOf_leaf [DecidableEq Party] (p q : Party) :
    (leaf q).leafCountOf p = if q = p then 1 else 0 :=
  rfl

@[simp]
theorem leafCountOf_threshold [DecidableEq Party] (p : Party) (k : ℕ)
    (args : List (ThresholdFormula Party)) :
    (threshold k args).leafCountOf p = (args.map (leafCountOf p)).sum :=
  leafCountOfList_eq_sum p args

/-- Sum of `φ.leafCountOf p` over all parties `p` equals `φ.leafCount`. -/
theorem sum_leafCountOf [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party) :
    ∑ p : Party, φ.leafCountOf p = φ.leafCount := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q => simp
  | threshold k args ih =>
    simp only [leafCountOf_threshold, leafCount_threshold]
    induction args with
    | nil => simp
    | cons c cs ihcs =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih c (by simp), ihcs (fun x hx => ih x (by simp [hx]))]

mutual

/-- Maximum gate fan-in (`args.length`) occurring anywhere in `φ` (`0` for a leaf). -/
@[expose] def maxFanin : ThresholdFormula Party → ℕ
  | .leaf _ => 0
  | .threshold _ args => max args.length (maxFaninList args)

/-- Helper computing the maximum `maxFanin` across child formulas. -/
@[expose] def maxFaninList : List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => max c.maxFanin (maxFaninList cs)

end

theorem length_le_maxFanin (k : ℕ) (args : List (ThresholdFormula Party)) :
    args.length ≤ (threshold k args).maxFanin :=
  le_max_left _ _

theorem maxFanin_le_of_mem_maxFaninList {c : ThresholdFormula Party}
    {args : List (ThresholdFormula Party)} (hc : c ∈ args) :
    c.maxFanin ≤ maxFaninList args := by
  induction args with
  | nil => simp at hc
  | cons a as ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hcs
    · exact le_max_left _ _
    · exact (ih hcs).trans (le_max_right _ _)

theorem maxFanin_le_of_mem {k : ℕ} {c : ThresholdFormula Party}
    {args : List (ThresholdFormula Party)} (hc : c ∈ args) :
    c.maxFanin ≤ (threshold k args).maxFanin :=
  (maxFanin_le_of_mem_maxFaninList hc).trans (le_max_right _ _)

mutual

/-- Boolean evaluation of a monotone threshold formula on coalition `S : Finset Party`. -/
@[expose] def eval [DecidableEq Party] (S : Finset Party) : ThresholdFormula Party → Bool
  | .leaf p => decide (p ∈ S)
  | .threshold k args => decide (k ≤ countTrue S args)

/-- Helper counting how many child formulas evaluate to `true` on `S`. -/
@[expose] def countTrue [DecidableEq Party] (S : Finset Party) :
    List (ThresholdFormula Party) → ℕ
  | [] => 0
  | c :: cs => (if c.eval S then 1 else 0) + countTrue S cs

end

theorem countTrue_eq_countP [DecidableEq Party] (S : Finset Party)
    (args : List (ThresholdFormula Party)) :
    countTrue S args = args.countP (eval S) := by
  induction args with
  | nil => rfl
  | cons c cs ih =>
    simp only [countTrue, List.countP_cons, ih]
    cases c.eval S <;> simp [Nat.add_comm]

@[simp]
theorem eval_leaf [DecidableEq Party] (S : Finset Party) (p : Party) :
    (leaf p).eval S = decide (p ∈ S) :=
  rfl

@[simp]
theorem eval_threshold [DecidableEq Party] (S : Finset Party) (k : ℕ)
    (args : List (ThresholdFormula Party)) :
    (threshold k args).eval S = decide (k ≤ args.countP (eval S)) := by
  simp [eval, countTrue_eq_countP]

/-- Evaluating a monotone threshold formula is monotone in the coalition `S`. -/
theorem eval_mono [DecidableEq Party] (φ : ThresholdFormula Party) :
    Monotone (fun S : Finset Party => φ.eval S = true) := by
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    intro S T hST hS
    simp only [eval_leaf, decide_eq_true_eq] at hS ⊢
    exact hST hS
  | threshold k args ih =>
    intro S T hST hS
    simp only [eval_threshold, decide_eq_true_eq] at hS ⊢
    have hcount : args.countP (eval S) ≤ args.countP (eval T) := by
      clear hS
      induction args with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.countP_cons]
        have hc : (if c.eval S = true then 1 else 0) ≤ if c.eval T = true then 1 else 0 := by
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 (ih c (by simp) hST h1))
          · exact Nat.zero_le 1
          · exact le_rfl
        have hcs := ihcs (fun x hx => ih x (by simp [hx]))
        omega
    exact hS.trans hcount

/-- The monotone `AccessStructure` recognized by a threshold formula `φ`. -/
@[expose] def accessStructure [DecidableEq Party] (φ : ThresholdFormula Party) :
    AccessStructure Party where
  authorized S := φ.eval S = true
  mono _ _ hST hS := eval_mono φ hST hS

@[simp]
theorem accessStructure_authorized_iff [DecidableEq Party] (φ : ThresholdFormula Party)
    (S : Finset Party) :
    φ.accessStructure.authorized S ↔ φ.eval S = true :=
  Iff.rfl

instance [DecidableEq Party] (φ : ThresholdFormula Party) (S : Finset Party) :
    Decidable (φ.accessStructure.authorized S) :=
  inferInstanceAs (Decidable (φ.eval S = true))

end Operations

section Compilation

mutual

/-- Recursive Shamir/Vandermonde row-substitution compiler converting a monotone threshold formula
`φ` into a `MonotoneSpanProgram F Party`, using evaluation points `pts : Fin n → F` with
`hφ : φ.maxFanin ≤ n` ([BonehShoup2023], Theorem 22.16). -/
@[expose] def toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) :
    (φ : ThresholdFormula Party) → φ.maxFanin ≤ n → MonotoneSpanProgram F Party
  | .leaf p, _ => MonotoneSpanProgram.ofParty F p
  | .threshold k args, hφ =>
    let hlen : args.length ≤ n := (length_le_maxFanin k args).trans hφ
    MonotoneSpanProgram.thresholdCompose k
      (fun i : Fin args.length => pts (Fin.castLE hlen i))
      (compileList pts args ((le_max_right _ _).trans hφ))

/-- Helper compiling a list of child formulas into `Fin args.length → MonotoneSpanProgram`. -/
@[expose] def compileList {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) :
    (args : List (ThresholdFormula Party)) → maxFaninList args ≤ n →
      Fin args.length → MonotoneSpanProgram F Party
  | [], _ => Fin.elim0
  | c :: cs, h =>
    Fin.cons (toMonotoneSpanProgram pts c ((le_max_left _ _).trans h))
      (compileList pts cs ((le_max_right _ _).trans h))

end

private theorem compileList_apply {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F)
    (args : List (ThresholdFormula Party))
    (h : maxFaninList args ≤ n) (i : Fin args.length) :
    compileList pts args h i =
      toMonotoneSpanProgram pts args[i.val]
        ((maxFanin_le_of_mem_maxFaninList (List.getElem_mem i.isLt)).trans h) := by
  induction args with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [compileList, Fin.cons_succ]
      exact ih ((le_max_right _ _).trans h) j

/-- Each party `p` receives exactly `φ.leafCountOf p` rows in `φ.toMonotoneSpanProgram pts hφ`. -/
theorem rowDim_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ}
    (pts : Fin n → F) (φ : ThresholdFormula Party) (hφ : φ.maxFanin ≤ n) (p : Party) :
    (toMonotoneSpanProgram pts φ hφ).rowDim p = φ.leafCountOf p := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q =>
    simp [toMonotoneSpanProgram, eq_comm]
  | threshold k args ih =>
    rw [toMonotoneSpanProgram, thresholdCompose_rowDim, leafCountOf_threshold]
    have hcongr :
        (fun i : Fin args.length =>
          (compileList pts args ((le_max_right _ _).trans hφ) i).rowDim p) =
          fun i : Fin args.length => args[i.val].leafCountOf p := by
      ext i
      rw [compileList_apply]
      exact ih args[i.val] (List.getElem_mem i.isLt) _
    rw [hcongr, ← Fin.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)

/-- Total row count of `φ.toMonotoneSpanProgram pts hφ` equals `φ.leafCount`
([BonehShoup2023], Theorem 22.16). -/
theorem sum_rowDim_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Semiring F] [Fintype Party] [DecidableEq Party] {n : ℕ}
    (pts : Fin n → F) (φ : ThresholdFormula Party) (hφ : φ.maxFanin ≤ n) :
    ∑ p : Party, (toMonotoneSpanProgram pts φ hφ).rowDim p = φ.leafCount := by
  simp_rw [rowDim_toMonotoneSpanProgram]
  exact φ.sum_leafCountOf

/-- For every valid formula, the column count `tailDim + 1` of `φ.toMonotoneSpanProgram pts hφ`
is at most `φ.leafCount`. -/
theorem tailDim_toMonotoneSpanProgram_add_one_le {F : Type u} {Party : Type v}
    [Semiring F] [DecidableEq Party] {n : ℕ} (pts : Fin n → F) (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n) :
    (toMonotoneSpanProgram pts φ hφ).tailDim + 1 ≤ φ.leafCount := by
  induction φ using ThresholdFormula.recOn' with
  | leaf q => simp [toMonotoneSpanProgram, ofParty]
  | threshold k args ih =>
    rw [isValid_threshold_iff] at hvalid
    rw [toMonotoneSpanProgram, thresholdCompose_tailDim, leafCount_threshold]
    have hsum :
        (∑ i : Fin args.length,
          (compileList pts args ((le_max_right _ _).trans hφ) i).tailDim) + args.length ≤
          (args.map leafCount).sum := by
      have hterm :
          ∀ i : Fin args.length,
            (compileList pts args ((le_max_right _ _).trans hφ) i).tailDim + 1 ≤
              args[i.val].leafCount := by
        intro i
        rw [compileList_apply]
        exact ih args[i.val] (List.getElem_mem i.isLt)
          (hvalid.right.right args[i.val] (List.getElem_mem i.isLt)) _
      have hsum_le :
          ∑ i : Fin args.length,
            ((compileList pts args ((le_max_right _ _).trans hφ) i).tailDim + 1) ≤
            ∑ i : Fin args.length, args[i.val].leafCount :=
        Finset.sum_le_sum fun i _ => hterm i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hsum_le
      have hmap : (args.map leafCount).sum = ∑ i : Fin args.length, args[i.val].leafCount := by
        rw [← Fin.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (by simp)
      omega
    omega

/-- **Exact Acceptance Equivalence** ([BonehShoup2023], Theorem 22.16): for any valid
monotone threshold formula `φ` and any injective nonzero evaluation-point assignment
`pts : Fin n → F` with `φ.maxFanin ≤ n`, `φ.toMonotoneSpanProgram pts hφ` accepts coalition `S`
iff `φ.eval S = true`. -/
theorem accepts_toMonotoneSpanProgram_iff {F : Type u} {Party : Type v}
    [Field F] [DecidableEq Party] {n : ℕ} {pts : Fin n → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n)
    (S : Finset Party) :
    (toMonotoneSpanProgram pts φ hφ).Accepts S ↔ φ.eval S = true := by
  classical
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    rw [toMonotoneSpanProgram, accepts_ofParty_iff, eval_leaf, decide_eq_true_eq]
  | threshold k args ih =>
    rw [isValid_threshold_iff] at hvalid
    have hlen : args.length ≤ n := (length_le_maxFanin k args).trans hφ
    have hsub_inj : Function.Injective (fun i : Fin args.length => pts (Fin.castLE hlen i)) :=
      fun _ _ h => Fin.ext (Fin.val_eq_of_eq (Fin.castLE_injective hlen (hpts_inj h)))
    have hsub_nz : ∀ i : Fin args.length, pts (Fin.castLE hlen i) ≠ 0 :=
      fun i => hpts_nz (Fin.castLE hlen i)
    rw [toMonotoneSpanProgram,
      accepts_thresholdCompose_iff hvalid.left hvalid.right.left hsub_inj hsub_nz,
      eval_threshold, decide_eq_true_eq]
    have hchild :
        ∀ i : Fin args.length,
          (compileList pts args ((le_max_right _ _).trans hφ) i).Accepts S ↔
            args[i.val].eval S = true := by
      intro i
      rw [compileList_apply]
      exact ih args[i.val] (List.getElem_mem i.isLt)
        (hvalid.right.right args[i.val] (List.getElem_mem i.isLt)) _
    have hfilt :
        (Finset.univ.filter fun i : Fin args.length =>
          (compileList pts args ((le_max_right _ _).trans hφ) i).Accepts S) =
          Finset.univ.filter fun i : Fin args.length => args[i.val].eval S = true := by
      ext i
      simp [hchild i]
    rw [hfilt, List.countP_eq_card_filter_getElem]
    rfl

/-- The access structure recognized by `φ.toMonotoneSpanProgram pts hφ` equals
`φ.accessStructure`. -/
theorem accessStructure_toMonotoneSpanProgram {F : Type u} {Party : Type v}
    [Field F] [DecidableEq Party] {n : ℕ} {pts : Fin n → F}
    (hpts_inj : Function.Injective pts) (hpts_nz : ∀ i, pts i ≠ 0)
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) (hφ : φ.maxFanin ≤ n) :
    (toMonotoneSpanProgram pts φ hφ).accessStructure = φ.accessStructure := by
  ext S
  exact accepts_toMonotoneSpanProgram_iff hpts_inj hpts_nz φ hvalid hφ S

private theorem exists_injective_nonzero_of_lt_card {F : Type u} [Field F] [Fintype F]
    {n : ℕ} (hn : n < Fintype.card F) :
    ∃ pts : Fin n → F, Function.Injective pts ∧ ∀ i, pts i ≠ 0 := by
  classical
  let nz := (Finset.univ : Finset F).erase 0
  have hcard : nz.card = Fintype.card F - 1 := Finset.card_erase_of_mem (Finset.mem_univ (0 : F))
  have hle : n ≤ Fintype.card { x : F // x ∈ nz } := by
    rw [Fintype.card_coe, hcard]
    omega
  obtain ⟨e⟩ := Fintype.truncEquivFin { x : F // x ∈ nz }
  refine ⟨fun i => (e.symm (Fin.castLE hle i)).val, ?_, ?_⟩
  · intro i j hij
    exact Fin.castLE_injective hle (e.symm.injective (Subtype.ext hij))
  · intro i
    exact (Finset.mem_erase.mp (e.symm (Fin.castLE hle i)).property).left

private theorem exists_injective_nonzero_of_infinite {F : Type u} [Field F] [Infinite F]
    (n : ℕ) : ∃ pts : Fin n → F, Function.Injective pts ∧ ∀ i, pts i ≠ 0 := by
  have hinf : ({ x : F | x ≠ 0 } : Set F).Infinite :=
    @Set.Infinite.mono F (Set.univ \ {(0 : F)}) { x : F | x ≠ 0 }
      (fun _ hx h0 => hx.right (Set.mem_singleton_iff.mpr h0))
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : F)))
  let emb : ℕ ↪ { x : F // x ≠ 0 } := hinf.natEmbedding
  refine ⟨fun i => (emb i.val).val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (emb.injective (Subtype.ext hij))
  · intro i
    exact (emb i.val).property

/-- **[BonehShoup2023], Theorem 22.16 (tracked in #5684)**, MSP form over finite fields: for every
valid monotone threshold formula `φ` and finite field `F` with `φ.maxFanin < Fintype.card F`, there
exists a `MonotoneSpanProgram F Party` recognizing `φ.accessStructure` with per-party row counts
`φ.leafCountOf`, total row count `φ.leafCount`, and column count at most `φ.leafCount`. -/
theorem exists_monotoneSpanProgram_of_lt_card {F : Type u} {Party : Type v}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) (hcard : φ.maxFanin < Fintype.card F) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = φ.accessStructure ∧
      (∀ p, P.rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, P.rowDim p = φ.leafCount ∧
      P.tailDim + 1 ≤ φ.leafCount := by
  obtain ⟨pts, hinj, hnz⟩ := exists_injective_nonzero_of_lt_card hcard
  refine ⟨toMonotoneSpanProgram pts φ le_rfl,
    accessStructure_toMonotoneSpanProgram hinj hnz φ hvalid le_rfl,
    rowDim_toMonotoneSpanProgram pts φ le_rfl,
    sum_rowDim_toMonotoneSpanProgram pts φ le_rfl,
    tailDim_toMonotoneSpanProgram_add_one_le pts φ hvalid le_rfl⟩

/-- **[BonehShoup2023], Theorem 22.16 (tracked in #5684)**, finite-field LSSS realization via
Construction 22.2 (`linearUniformAccessScheme`): for every valid monotone threshold formula `φ` and
finite field `F` with `φ.maxFanin < Fintype.card F`, there exists a linear secret-sharing scheme
over `F` recognizing `φ.accessStructure` under uniform key sampling, with per-party share
dimension `φ.leafCountOf p`, total share dimension `φ.leafCount`, and randomness dimension strictly
less than `φ.leafCount`. -/
theorem exists_linearUniformAccessScheme_of_lt_card {F : Type u} {Party : Type v}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] (φ : ThresholdFormula Party)
    (hvalid : φ.IsValid) (hcard : φ.maxFanin < Fintype.card F) :
    ∃ (tailDim : ℕ) (rowDim : Party → ℕ)
      (scheme : AccessScheme F (Fin tailDim → F) Party (fun p => Fin (rowDim p) → F)),
      scheme.access = φ.accessStructure ∧
      scheme.sources =
        SourceClass.singleton (Cslib.Probability.PMF.uniformOfFintype (Fin tailDim → F)) ∧
      (∀ p, rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, rowDim p = φ.leafCount ∧
      tailDim + 1 ≤ φ.leafCount := by
  obtain ⟨pts, hinj, hnz⟩ := exists_injective_nonzero_of_lt_card hcard
  let P := toMonotoneSpanProgram pts φ le_rfl
  refine ⟨P.tailDim, P.rowDim, linearUniformAccessScheme P, ?_, rfl,
    rowDim_toMonotoneSpanProgram pts φ le_rfl,
    sum_rowDim_toMonotoneSpanProgram pts φ le_rfl,
    tailDim_toMonotoneSpanProgram_add_one_le pts φ hvalid le_rfl⟩
  rw [linearUniformAccessScheme_access]
  exact accessStructure_toMonotoneSpanProgram hinj hnz φ hvalid le_rfl

/-- **[BonehShoup2023], Theorem 22.16 (tracked in #5684)**, MSP form over infinite fields: every
valid monotone threshold formula `φ` has a `MonotoneSpanProgram F Party` recognizing
`φ.accessStructure` with total row count `φ.leafCount` and column count at most `φ.leafCount`. -/
theorem exists_monotoneSpanProgram_of_infinite {F : Type u} {Party : Type v}
    [Field F] [Infinite F] [Fintype Party] [DecidableEq Party]
    (φ : ThresholdFormula Party) (hvalid : φ.IsValid) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = φ.accessStructure ∧
      (∀ p, P.rowDim p = φ.leafCountOf p) ∧
      ∑ p : Party, P.rowDim p = φ.leafCount ∧
      P.tailDim + 1 ≤ φ.leafCount := by
  obtain ⟨pts, hinj, hnz⟩ := exists_injective_nonzero_of_infinite (F := F) φ.maxFanin
  refine ⟨toMonotoneSpanProgram pts φ le_rfl,
    accessStructure_toMonotoneSpanProgram hinj hnz φ hvalid le_rfl,
    rowDim_toMonotoneSpanProgram pts φ le_rfl,
    sum_rowDim_toMonotoneSpanProgram pts φ le_rfl,
    tailDim_toMonotoneSpanProgram_add_one_le pts φ hvalid le_rfl⟩

end Compilation

end ThresholdFormula

end Cslib.Crypto.Protocols.SecretSharing
