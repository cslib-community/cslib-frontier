/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic Bulletproofs Inner-Product Argument (IPA) Folding and Extraction

Formalizes the algebraic halving inner-product argument (IPA) folding and single-step extraction
core motivated by Bünz, Bootle, Boneh, Poelstra, Wuille, and Maxwell (*Bulletproofs: Short
Proofs for Confidential Transactions and More*, IEEE S&P 2018; building on Bootle et al.,
EUROCRYPT 2016) over any field `F` and `F`-module `G`, with vector lengths indexed by powers of
two `2 ^ k`.

A Pedersen-style vector commitment ([Pedersen1991]) to witness vectors `a, b : Fin n → F` under
generators `g, h : Fin n → G` and binding base `u : G` is defined by
`ipaCommit gens ⟨a, b⟩ = ∑ i, a i • gens.g i + ∑ i, b i • gens.h i + dotProduct a b • gens.u`.

## Scope

This module formalizes only deterministic completeness on fixed challenges (`ipaVerifies_ipaProve`,
`ipaVerify_ipaProve_eq_true`), single-step 4-challenge algebraic extraction (`ipaExtract3_spec`,
`ipaExtractStep`, `ipaExtractStep_of_foldWitness`, `foldWitness_of_ipaExtractStep_eq_witness`), and
its recursive composition over a given `4 ^ k`-leaf accepting transcript tree (`IPATree.extract`):

* Producing such a tree by rewinding a prover, interactive soundness / witness-extended emulation,
  Fiat–Shamir random-oracle security, and computational discrete-log reductions remain out of
  scope (multi-round tree forking is tracked in #12979).
* Bünz et al. (IEEE S&P 2018) and Bootle et al. (EUROCRYPT 2016) are cited as plain-prose
  background only; no section, page, or theorem locators are claimed or registered in
  `CslibFrontierResults/`.

## Main definitions

* `Cslib.Crypto.Protocols.BulletproofIPA.IPAGens`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPAWitness`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaCommit`: vector generators, witnesses, and commitments.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPARound`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaCrossTerms`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFoldGenerators`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFoldWitness`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFoldTarget`: single halving step from dimension
  `2 ^ (k + 1)` to `2 ^ k` on nonzero challenge `x : Fˣ`.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPAProof`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaProve`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFinalGens`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaFinalTarget`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPAVerifies`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerify`: `k`-round recursive IPA prover and verifier.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPABasisDecomp`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaBasisCommit`,
  `Cslib.Crypto.Protocols.BulletproofIPA.DLRelation`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPATripleDecomp`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtract3`: generator-basis decompositions,
  discrete-log relations, and 3-transcript `(L, P, R)` extraction.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPAExtractResult`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtractStepScalar`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtractStep`: constructive pure-scalar and
  group-level single-step algebraic extractors from four nonzero challenges with pairwise distinct
  squares.
* `Cslib.Crypto.Protocols.BulletproofIPA.IPATree`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPATree.Accepts`,
  `Cslib.Crypto.Protocols.BulletproofIPA.DLRelation.ofFold`,
  `Cslib.Crypto.Protocols.BulletproofIPA.IPATree.extract`: `4 ^ k`-leaf transcript trees with four
  distinct-square challenges per node, their acceptance, lifting of relations through one fold,
  and the recursive tree extractor returning an opening of `P` or a relation among `gens`.

## Main results

* `Cslib.Crypto.Protocols.BulletproofIPA.ipaCommit_fold`: exact single-round folding identity
  `ipaCommit (ipaFoldGenerators gens x) (ipaFoldWitness w x) = ipaFoldTarget P round x`.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerify_eq_true_iff`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerifies_ipaProve`,
  `Cslib.Crypto.Protocols.BulletproofIPA.ipaVerify_ipaProve_eq_true`: recursive completeness for all
  depths `k` and all nonzero challenges `xs : Fin k → Fˣ`.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtract3_spec`: exact generator-basis reconstruction
  of `(L, P, R)` from three transcripts.
* `Cslib.Crypto.Protocols.BulletproofIPA.ipaExtractStep_of_foldWitness`,
  `Cslib.Crypto.Protocols.BulletproofIPA.foldWitness_of_ipaExtractStep_eq_witness`: witness-branch
  specifications for `ipaExtractStep`.

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991].
-/

public section

namespace Cslib.Crypto.Protocols.BulletproofIPA

section Splitting

/-- Left-half embedding `Fin (2 ^ k) → Fin (2 ^ (k + 1))`. -/
@[expose] def leftIdx {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.le_add_right _ _)⟩

/-- Right-half embedding `Fin (2 ^ k) → Fin (2 ^ (k + 1))`. -/
@[expose] def rightIdx {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i.val, by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left i.isLt (2 ^ k)⟩

private def splitPowTwoEquiv (k : ℕ) : (Fin (2 ^ k) ⊕ Fin (2 ^ k)) ≃ Fin (2 ^ (k + 1)) where
  toFun := Sum.elim leftIdx rightIdx
  invFun j :=
    if h : j.val < 2 ^ k then Sum.inl ⟨j.val, h⟩
    else Sum.inr ⟨j.val - 2 ^ k, by
      have hj : j.val < 2 ^ k + 2 ^ k := by
        rw [← Nat.mul_two, ← Nat.pow_succ]
        exact j.isLt
      omega⟩
  left_inv
    | Sum.inl i => by simp [leftIdx, i.isLt]
    | Sum.inr i => by
      have hnot : ¬ (2 ^ k + i.val < 2 ^ k) := by omega
      simp [rightIdx, hnot]
  right_inv j := by
    by_cases h : j.val < 2 ^ k
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      refine Fin.ext ?_
      change 2 ^ k + (j.val - 2 ^ k) = j.val
      omega

/-- Left half of a length-`2 ^ (k + 1)` vector. -/
@[expose] def leftHalf {k : ℕ} {α : Type*} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v (leftIdx i)

/-- Right half of a length-`2 ^ (k + 1)` vector. -/
@[expose] def rightHalf {k : ℕ} {α : Type*} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v (rightIdx i)

/-- Concatenate left and right halves of length `2 ^ k` into a length-`2 ^ (k + 1)` vector. -/
@[expose] def combineHalves {k : ℕ} {α : Type*} (l r : Fin (2 ^ k) → α) :
    Fin (2 ^ (k + 1)) → α :=
  fun j =>
    if h : j.val < 2 ^ k then l ⟨j.val, h⟩
    else r ⟨j.val - 2 ^ k, by
      have hj : j.val < 2 ^ k + 2 ^ k := by
        rw [← Nat.mul_two, ← Nat.pow_succ]
        exact j.isLt
      omega⟩

/-- Left-half projection of `combineHalves`. -/
theorem combineHalves_leftIdx {k : ℕ} {α : Type*} (l r : Fin (2 ^ k) → α)
    (i : Fin (2 ^ k)) :
    combineHalves l r (leftIdx i) = l i := by
  simp [combineHalves, leftIdx, i.isLt]

/-- Right-half projection of `combineHalves`. -/
theorem combineHalves_rightIdx {k : ℕ} {α : Type*} (l r : Fin (2 ^ k) → α)
    (i : Fin (2 ^ k)) :
    combineHalves l r (rightIdx i) = r i := by
  have hnot : ¬ (2 ^ k + i.val < 2 ^ k) := by omega
  simp [combineHalves, rightIdx, hnot]

private theorem sum_pow_two_succ {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (2 ^ (k + 1)) → M) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      (∑ i : Fin (2 ^ k), f (leftIdx i)) + (∑ i : Fin (2 ^ k), f (rightIdx i)) := by
  rw [← Fintype.sum_equiv (splitPowTwoEquiv k) (fun s => f (splitPowTwoEquiv k s)) f
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  simp only [splitPowTwoEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]

end Splitting

section Commitments

/-- Pedersen-style vector commitment generators `(g, h)` of length `n` and scalar base `u`. -/
structure IPAGens (F G : Type*) (n : ℕ) where
  /-- Generators for the left witness vector `a`. -/
  g : Fin n → G
  /-- Generators for the right witness vector `b`. -/
  h : Fin n → G
  /-- Generator for the inner-product scalar `dotProduct a b`. -/
  u : G

/-- Witness pair `(a, b)` of length `n`. -/
@[ext] structure IPAWitness (F : Type*) (n : ℕ) where
  /-- Left witness vector. -/
  a : Fin n → F
  /-- Right witness vector. -/
  b : Fin n → F
  deriving DecidableEq

/-- Combined Pedersen vector commitment `∑ a_i • g_i + ∑ b_i • h_i + dotProduct a b • u`. -/
@[expose] def ipaCommit {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (w : IPAWitness F n) : G :=
  (∑ i : Fin n, w.a i • gens.g i) + (∑ i : Fin n, w.b i • gens.h i) + dotProduct w.a w.b • gens.u

end Commitments

section Folding

/-- One round's cross-term commitments `(L, R)`. -/
@[ext] structure IPARound (G : Type*) where
  /-- Cross-term commitment scaled by `x ^ 2`. -/
  L : G
  /-- Cross-term commitment scaled by `x⁻¹ ^ 2`. -/
  R : G
  deriving DecidableEq

/-- Prover cross-term message `(L, R)` for one halving step. -/
@[expose] def ipaCrossTerms {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) :
    IPARound G :=
  ⟨(∑ i : Fin (2 ^ k), leftHalf w.a i • rightHalf gens.g i) +
      (∑ i : Fin (2 ^ k), rightHalf w.b i • leftHalf gens.h i) +
      dotProduct (leftHalf w.a) (rightHalf w.b) • gens.u,
   (∑ i : Fin (2 ^ k), rightHalf w.a i • leftHalf gens.g i) +
      (∑ i : Fin (2 ^ k), leftHalf w.b i • rightHalf gens.h i) +
      dotProduct (rightHalf w.a) (leftHalf w.b) • gens.u⟩

/-- Fold generators from dimension `2 ^ (k + 1)` to `2 ^ k` on nonzero challenge `x : Fˣ`. -/
@[expose] def ipaFoldGenerators {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) : IPAGens F G (2 ^ k) where
  g i := (x⁻¹ : Fˣ).val • leftHalf gens.g i + x.val • rightHalf gens.g i
  h i := x.val • leftHalf gens.h i + (x⁻¹ : Fˣ).val • rightHalf gens.h i
  u := gens.u

/-- Fold witness vectors from dimension `2 ^ (k + 1)` to `2 ^ k` on nonzero challenge `x : Fˣ`. -/
@[expose] def ipaFoldWitness {F : Type*} [Field F]
    {k : ℕ} (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) : IPAWitness F (2 ^ k) where
  a i := x.val * leftHalf w.a i + (x⁻¹ : Fˣ).val * rightHalf w.a i
  b i := (x⁻¹ : Fˣ).val * leftHalf w.b i + x.val * rightHalf w.b i

/-- Folded target commitment `x ^ 2 • L + P + x⁻¹ ^ 2 • R`. -/
@[expose] def ipaFoldTarget {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P : G) (round : IPARound G) (x : Fˣ) : G :=
  (x.val ^ 2) • round.L + P + ((x⁻¹ : Fˣ).val ^ 2) • round.R

private theorem smul_sum_fold {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (α : Fˣ) (u : Fin (2 ^ (k + 1)) → F) (g : Fin (2 ^ (k + 1)) → G) :
    (∑ i : Fin (2 ^ k),
        (α.val * leftHalf u i + (α⁻¹ : Fˣ).val * rightHalf u i) •
          ((α⁻¹ : Fˣ).val • leftHalf g i + α.val • rightHalf g i)) =
      (α.val ^ 2) • (∑ i : Fin (2 ^ k), leftHalf u i • rightHalf g i) +
        (∑ i : Fin (2 ^ (k + 1)), u i • g i) +
        ((α⁻¹ : Fˣ).val ^ 2) • (∑ i : Fin (2 ^ k), rightHalf u i • leftHalf g i) := by
  have hterm (i : Fin (2 ^ k)) :
      (α.val * leftHalf u i + (α⁻¹ : Fˣ).val * rightHalf u i) •
        ((α⁻¹ : Fˣ).val • leftHalf g i + α.val • rightHalf g i) =
        (α.val ^ 2) • (leftHalf u i • rightHalf g i) +
          (leftHalf u i • leftHalf g i + rightHalf u i • rightHalf g i) +
          ((α⁻¹ : Fˣ).val ^ 2) • (rightHalf u i • leftHalf g i) := by
    simp only [smul_add, smul_smul, add_mul, add_smul]
    have h1 : α.val * leftHalf u i * (α⁻¹ : Fˣ).val = leftHalf u i := by
      rw [mul_right_comm, Units.mul_inv, one_mul]
    have h2 : (α⁻¹ : Fˣ).val * rightHalf u i * α.val = rightHalf u i := by
      rw [mul_right_comm, Units.inv_mul, one_mul]
    rw [h1, h2, show α.val * leftHalf u i * α.val = α.val ^ 2 * leftHalf u i by ring,
      show (α⁻¹ : Fˣ).val * rightHalf u i * (α⁻¹ : Fˣ).val =
        (α⁻¹ : Fˣ).val ^ 2 * rightHalf u i by ring]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_pow_two_succ (fun i => u i • g i)]
  rfl

private theorem dotProduct_fold {F : Type*} [Field F] {k : ℕ}
    (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    dotProduct (ipaFoldWitness w x).a (ipaFoldWitness w x).b =
      (x.val ^ 2) * dotProduct (leftHalf w.a) (rightHalf w.b) +
        dotProduct w.a w.b +
        ((x⁻¹ : Fˣ).val ^ 2) * dotProduct (rightHalf w.a) (leftHalf w.b) := by
  have hterm (i : Fin (2 ^ k)) :
      (ipaFoldWitness w x).a i * (ipaFoldWitness w x).b i =
        (x.val ^ 2) * (leftHalf w.a i * rightHalf w.b i) +
          (leftHalf w.a i * leftHalf w.b i + rightHalf w.a i * rightHalf w.b i) +
          ((x⁻¹ : Fˣ).val ^ 2) * (rightHalf w.a i * leftHalf w.b i) := by
    simp only [ipaFoldWitness, Units.val_inv_eq_inv_val]
    field_simp [x.ne_zero]
    ring
  simp only [dotProduct]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [leftHalf, rightHalf]
  rw [← sum_pow_two_succ (fun i => w.a i * w.b i)]

/-- Exact single-round Bulletproofs IPA folding identity: folding generators and witness vectors on
challenge `x : Fˣ` yields commitment `(x.val ^ 2) • L + P + ((x⁻¹).val ^ 2) • R`. -/
theorem ipaCommit_fold {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    ipaCommit (ipaFoldGenerators gens x) (ipaFoldWitness w x) =
      ipaFoldTarget (ipaCommit gens w) (ipaCrossTerms gens w) x := by
  have hg := smul_sum_fold x w.a gens.g
  have hh := smul_sum_fold x⁻¹ w.b gens.h
  simp only [inv_inv] at hh
  simp only [ipaCommit, ipaFoldTarget, ipaCrossTerms, smul_add]
  rw [dotProduct_fold]
  simp only [ipaFoldWitness, ipaFoldGenerators]
  rw [hg, hh]
  simp only [add_smul, smul_smul]
  abel

end Folding

section Protocol

/-- Full `k`-round recursive IPA proof transcript (`k` pairs `(L, R)` plus final scalars). -/
structure IPAProof (F G : Type*) (k : ℕ) where
  /-- Round-by-round cross-term pairs from round `0` (length `2 ^ k`) to round `k - 1`. -/
  rounds : Fin k → IPARound G
  /-- Final scalar `a_0` at dimension `2 ^ 0 = 1`. -/
  finalA : F
  /-- Final scalar `b_0` at dimension `2 ^ 0 = 1`. -/
  finalB : F

/-- Recursive Bulletproofs IPA prover running `k` halving rounds on challenges `xs : Fin k → Fˣ`. -/
@[expose] def ipaProve {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    {k : ℕ} → IPAGens F G (2 ^ k) → IPAWitness F (2 ^ k) → (Fin k → Fˣ) → IPAProof F G k
  | 0, _, w, _ => ⟨Fin.elim0, w.a 0, w.b 0⟩
  | _ + 1, gens, w, xs =>
    let round := ipaCrossTerms gens w
    let sub := ipaProve (ipaFoldGenerators gens (xs 0)) (ipaFoldWitness w (xs 0)) (Fin.tail xs)
    ⟨Fin.cons round sub.rounds, sub.finalA, sub.finalB⟩

/-- Fold generators recursively through all `k` verifier challenges `xs : Fin k → Fˣ`. -/
@[expose] def ipaFinalGens {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    {k : ℕ} → IPAGens F G (2 ^ k) → (Fin k → Fˣ) → IPAGens F G 1
  | 0, gens, _ => gens
  | _ + 1, gens, xs => ipaFinalGens (ipaFoldGenerators gens (xs 0)) (Fin.tail xs)

/-- Fold target commitment `P` through all `k` round messages and challenges `xs`. -/
@[expose] def ipaFinalTarget {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    {k : ℕ} → G → (Fin k → IPARound G) → (Fin k → Fˣ) → G
  | 0, P, _, _ => P
  | _ + 1, P, rounds, xs =>
    ipaFinalTarget (ipaFoldTarget P (rounds 0) (xs 0)) (Fin.tail rounds) (Fin.tail xs)

/-- Propositional verification predicate for a `k`-round IPA proof `pf` against target `P`. -/
@[expose] def IPAVerifies {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ k)) (P : G) (xs : Fin k → Fˣ) (pf : IPAProof F G k) :
    Prop :=
  ipaCommit (ipaFinalGens gens xs) ⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ =
    ipaFinalTarget P pf.rounds xs

/-- Boolean verifier for a `k`-round IPA proof `pf` against target commitment `P`. -/
@[expose] def ipaVerify {F G : Type*} [Field F] [AddCommGroup G] [Module F G] [DecidableEq G]
    {k : ℕ} (gens : IPAGens F G (2 ^ k)) (P : G) (xs : Fin k → Fˣ) (pf : IPAProof F G k) :
    Bool :=
  decide (ipaCommit (ipaFinalGens gens xs) ⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ =
    ipaFinalTarget P pf.rounds xs)

theorem ipaVerify_eq_true_iff {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] {k : ℕ} (gens : IPAGens F G (2 ^ k)) (P : G) (xs : Fin k → Fˣ)
    (pf : IPAProof F G k) :
    ipaVerify gens P xs pf = true ↔ IPAVerifies gens P xs pf := by
  simp only [ipaVerify, IPAVerifies, decide_eq_true_eq]

/-- Recursive completeness of `ipaProve` with respect to `IPAVerifies` for every depth `k` and
challenge tuple `xs : Fin k → Fˣ`. -/
theorem ipaVerifies_ipaProve {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (gens : IPAGens F G (2 ^ k)) (w : IPAWitness F (2 ^ k)) (xs : Fin k → Fˣ),
      IPAVerifies gens (ipaCommit gens w) xs (ipaProve gens w xs)
  | 0, gens, w, xs => by
    simp only [IPAVerifies, ipaProve, ipaFinalGens, ipaFinalTarget]
    have ha : (fun _ : Fin 1 => w.a 0) = w.a := funext fun i => by fin_cases i; rfl
    have hb : (fun _ : Fin 1 => w.b 0) = w.b := funext fun i => by fin_cases i; rfl
    rw [ha, hb]
    rfl
  | k + 1, gens, w, xs => by
    simp only [IPAVerifies, ipaProve, ipaFinalGens, ipaFinalTarget, Fin.cons_zero, Fin.tail_cons]
    have hstep := ipaVerifies_ipaProve (k := k)
      (ipaFoldGenerators gens (xs 0)) (ipaFoldWitness w (xs 0)) (Fin.tail xs)
    simpa only [IPAVerifies, ipaCommit_fold] using hstep

/-- Executable boolean completeness of `ipaVerify (ipaProve gens w xs)`. -/
theorem ipaVerify_ipaProve_eq_true {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    [DecidableEq G] {k : ℕ} (gens : IPAGens F G (2 ^ k)) (w : IPAWitness F (2 ^ k))
    (xs : Fin k → Fˣ) :
    ipaVerify gens (ipaCommit gens w) xs (ipaProve gens w xs) = true :=
  (ipaVerify_eq_true_iff gens (ipaCommit gens w) xs (ipaProve gens w xs)).mpr
    (ipaVerifies_ipaProve gens w xs)

end Protocol

section Extraction

/-- Coordinate decomposition of a group element in the generator basis `(g, h, u)`. -/
@[ext] structure IPABasisDecomp (F : Type*) (n : ℕ) where
  /-- Coefficients on `g_0, ..., g_{n-1}`. -/
  a : Fin n → F
  /-- Coefficients on `h_0, ..., h_{n-1}`. -/
  b : Fin n → F
  /-- Coefficient on `u`. -/
  z : F
  deriving DecidableEq

/-- Evaluate a generator-basis decomposition in `G`. -/
@[expose] def ipaBasisCommit {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (d : IPABasisDecomp F n) : G :=
  (∑ i : Fin n, d.a i • gens.g i) + (∑ i : Fin n, d.b i • gens.h i) + d.z • gens.u

private def basisAdd {F : Type*} [Add F] {n : ℕ}
    (d₁ d₂ : IPABasisDecomp F n) : IPABasisDecomp F n where
  a i := d₁.a i + d₂.a i
  b i := d₁.b i + d₂.b i
  z := d₁.z + d₂.z

private def basisSub {F : Type*} [Sub F] {n : ℕ}
    (d₁ d₂ : IPABasisDecomp F n) : IPABasisDecomp F n where
  a i := d₁.a i - d₂.a i
  b i := d₁.b i - d₂.b i
  z := d₁.z - d₂.z

private def basisSMul {F : Type*} [Mul F] {n : ℕ}
    (c : F) (d : IPABasisDecomp F n) : IPABasisDecomp F n where
  a i := c * d.a i
  b i := c * d.b i
  z := c * d.z

private theorem ipaBasisCommit_add {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (d₁ d₂ : IPABasisDecomp F n) :
    ipaBasisCommit gens (basisAdd d₁ d₂) = ipaBasisCommit gens d₁ + ipaBasisCommit gens d₂ := by
  simp only [ipaBasisCommit, basisAdd, add_smul, Finset.sum_add_distrib]
  abel

private theorem ipaBasisCommit_sub {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (d₁ d₂ : IPABasisDecomp F n) :
    ipaBasisCommit gens (basisSub d₁ d₂) = ipaBasisCommit gens d₁ - ipaBasisCommit gens d₂ := by
  simp only [ipaBasisCommit, basisSub, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem ipaBasisCommit_smul {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (c : F) (d : IPABasisDecomp F n) :
    ipaBasisCommit gens (basisSMul c d) = c • ipaBasisCommit gens d := by
  simp only [ipaBasisCommit, basisSMul, smul_add, Finset.smul_sum, smul_smul]

private theorem ipaBasisCommit_sum {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n m : ℕ} (gens : IPAGens F G n) (d : Fin m → IPABasisDecomp F n) :
    ipaBasisCommit gens
        ⟨fun i => ∑ j : Fin m, (d j).a i,
          fun i => ∑ j : Fin m, (d j).b i,
          ∑ j : Fin m, (d j).z⟩ =
      ∑ j : Fin m, ipaBasisCommit gens (d j) := by
  simp only [ipaBasisCommit, Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (d j).a i • gens.g i)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (d j).b i • gens.h i)]
  simp only [Finset.sum_add_distrib]

/-- Non-trivial discrete-log / binding relation among the generators `(gens.g, gens.h, gens.u)`. -/
structure DLRelation {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) where
  /-- Coefficients of a non-trivial vanishing linear combination. -/
  coeffs : IPABasisDecomp F n
  /-- At least one coefficient is nonzero. -/
  nontrivial : (∃ i, coeffs.a i ≠ 0) ∨ (∃ i, coeffs.b i ≠ 0) ∨ coeffs.z ≠ 0
  /-- The linear combination evaluates to `0 : G`. -/
  sum_eq_zero : ipaBasisCommit gens coeffs = 0

/-- Expand a folded witness `w'` at nonzero challenge `x` into its length-`2 ^ (k + 1)`
generator-basis coordinates. -/
@[expose] def ipaFoldDecomp {F : Type*} [Field F] {k : ℕ}
    (x : Fˣ) (w' : IPAWitness F (2 ^ k)) : IPABasisDecomp F (2 ^ (k + 1)) where
  a := combineHalves (fun i => (x⁻¹ : Fˣ).val * w'.a i) (fun i => x.val * w'.a i)
  b := combineHalves (fun i => x.val * w'.b i) (fun i => (x⁻¹ : Fˣ).val * w'.b i)
  z := dotProduct w'.a w'.b

/-- Unfolding a folded-basis decomposition with arbitrary `u`-coefficient `z`. -/
private theorem ipaBasisCommit_unfold {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) (w' : IPAWitness F (2 ^ k)) (z : F) :
    ipaBasisCommit gens ⟨(ipaFoldDecomp x w').a, (ipaFoldDecomp x w').b, z⟩ =
      ipaBasisCommit (ipaFoldGenerators gens x) ⟨w'.a, w'.b, z⟩ := by
  simp only [ipaBasisCommit, ipaFoldDecomp, ipaFoldGenerators, smul_add,
    smul_smul, Finset.sum_add_distrib]
  rw [sum_pow_two_succ (fun j => combineHalves _ _ j • gens.g j),
    sum_pow_two_succ (fun j => combineHalves _ _ j • gens.h j)]
  simp_rw [combineHalves_leftIdx, combineHalves_rightIdx, mul_comm (w'.a _) _,
    mul_comm (w'.b _) _]
  rfl

private theorem ipaBasisCommit_foldDecomp {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) (w' : IPAWitness F (2 ^ k)) :
    ipaBasisCommit gens (ipaFoldDecomp x w') = ipaCommit (ipaFoldGenerators gens x) w' :=
  ipaBasisCommit_unfold gens x w' _

private def ipaVandermonde3 {F : Type*} [Field F] (y : Fin 3 → F) (j k : Fin 3) : F :=
  match k with
  | 0 => 1
  | 1 => y j
  | 2 => y j ^ 2

private def lagrangeDenom {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 0 - y 1) * (y 0 - y 2)
  | 1 => (y 1 - y 0) * (y 1 - y 2)
  | 2 => (y 2 - y 0) * (y 2 - y 1)

private def ipaLagrangeR {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 1 * y 2) / lagrangeDenom y 0
  | 1 => (y 0 * y 2) / lagrangeDenom y 1
  | 2 => (y 0 * y 1) / lagrangeDenom y 2

private def ipaLagrangeP {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => -(y 1 + y 2) / lagrangeDenom y 0
  | 1 => -(y 0 + y 2) / lagrangeDenom y 1
  | 2 => -(y 0 + y 1) / lagrangeDenom y 2

private def ipaLagrangeL {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => 1 / lagrangeDenom y 0
  | 1 => 1 / lagrangeDenom y 1
  | 2 => 1 / lagrangeDenom y 2

private def ipaVandermonde3Inv {F : Type*} [Field F] (y : Fin 3 → F) (k j : Fin 3) : F :=
  match k with
  | 0 => ipaLagrangeR y j
  | 1 => ipaLagrangeP y j
  | 2 => ipaLagrangeL y j

private theorem ipaVandermonde3Inv_mul {F : Type*} [Field F] {y : Fin 3 → F}
    (hy : Pairwise (fun i j => y i ≠ y j)) (k m : Fin 3) :
    (∑ j : Fin 3, ipaVandermonde3Inv y k j * ipaVandermonde3 y j m) =
      if k = m then 1 else 0 := by
  have h01 : y 0 - y 1 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h02 : y 0 - y 2 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h10 : y 1 - y 0 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h12 : y 1 - y 2 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h20 : y 2 - y 0 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h21 : y 2 - y 1 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    fin_cases k <;>
      simp only [Fin.sum_univ_three, ipaVandermonde3Inv, ipaVandermonde3,
        ipaLagrangeR, ipaLagrangeP, ipaLagrangeL, lagrangeDenom] <;>
      field_simp [h01, h02, h10, h12, h20, h21] <;>
      ring
  · rw [ite_eq_right_iff.mpr fun h => absurd h hkm]
    fin_cases k <;> fin_cases m
    all_goals first
      | exact absurd rfl hkm
      | simp only [Fin.sum_univ_three, ipaVandermonde3Inv, ipaVandermonde3,
          ipaLagrangeR, ipaLagrangeP, ipaLagrangeL, lagrangeDenom]
        field_simp [h01, h02, h10, h12, h20, h21]
        ring

/-- Generator-basis decompositions for the triple `(L, P, R)` extracted from three transcripts. -/
structure IPATripleDecomp (F : Type*) (n : ℕ) where
  /-- Extracted decomposition of `L`. -/
  L : IPABasisDecomp F n
  /-- Extracted decomposition of `P`. -/
  P : IPABasisDecomp F n
  /-- Extracted decomposition of `R`. -/
  R : IPABasisDecomp F n

private def weightedDecomp {F : Type*} [Field F] {k : ℕ}
    (c : Fin 3 → F) (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ (k + 1)) where
  a i := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (ipaFoldDecomp (x j) (w' j)).a i
  b i := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (ipaFoldDecomp (x j) (w' j)).b i
  z := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (ipaFoldDecomp (x j) (w' j)).z

/-- Extract explicit generator-basis decompositions `(L, P, R)` from three nonzero challenges
`x : Fin 3 → Fˣ` and folded witnesses `w' : Fin 3 → IPAWitness F (2 ^ k)` by inverting the
`3 × 3` Vandermonde system `[1, x_j ^ 2, x_j ^ 4]`. -/
def ipaExtract3 {F : Type*} [Field F] {k : ℕ}
    (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    IPATripleDecomp F (2 ^ (k + 1)) :=
  let y : Fin 3 → F := fun j => (x j).val ^ 2
  { L := weightedDecomp (ipaLagrangeL y) x w'
    P := weightedDecomp (ipaLagrangeP y) x w'
    R := weightedDecomp (ipaLagrangeR y) x w' }

/-- Explicit 3-term Lagrange coordinate formulas for `ipaExtract3`. -/
theorem ipaExtract3_coords {F : Type*} [Field F] {k : ℕ}
    (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    let y : Fin 3 → F := fun j => (x j).val ^ 2
    let f (j : Fin 3) := ipaFoldDecomp (x j) (w' j)
    let cL : Fin 3 → F := ![
      (1 / ((y 0 - y 1) * (y 0 - y 2))) * y 0,
      (1 / ((y 1 - y 0) * (y 1 - y 2))) * y 1,
      (1 / ((y 2 - y 0) * (y 2 - y 1))) * y 2]
    let cP : Fin 3 → F := ![
      (-(y 1 + y 2) / ((y 0 - y 1) * (y 0 - y 2))) * y 0,
      (-(y 0 + y 2) / ((y 1 - y 0) * (y 1 - y 2))) * y 1,
      (-(y 0 + y 1) / ((y 2 - y 0) * (y 2 - y 1))) * y 2]
    let cR : Fin 3 → F := ![
      ((y 1 * y 2) / ((y 0 - y 1) * (y 0 - y 2))) * y 0,
      ((y 0 * y 2) / ((y 1 - y 0) * (y 1 - y 2))) * y 1,
      ((y 0 * y 1) / ((y 2 - y 0) * (y 2 - y 1))) * y 2]
    (ipaExtract3 x w').L =
        ⟨fun i => cL 0 * (f 0).a i + (cL 1 * (f 1).a i + cL 2 * (f 2).a i),
          fun i => cL 0 * (f 0).b i + (cL 1 * (f 1).b i + cL 2 * (f 2).b i),
          cL 0 * (f 0).z + (cL 1 * (f 1).z + cL 2 * (f 2).z)⟩ ∧
      (ipaExtract3 x w').P =
        ⟨fun i => cP 0 * (f 0).a i + (cP 1 * (f 1).a i + cP 2 * (f 2).a i),
          fun i => cP 0 * (f 0).b i + (cP 1 * (f 1).b i + cP 2 * (f 2).b i),
          cP 0 * (f 0).z + (cP 1 * (f 1).z + cP 2 * (f 2).z)⟩ ∧
      (ipaExtract3 x w').R =
        ⟨fun i => cR 0 * (f 0).a i + (cR 1 * (f 1).a i + cR 2 * (f 2).a i),
          fun i => cR 0 * (f 0).b i + (cR 1 * (f 1).b i + cR 2 * (f 2).b i),
          cR 0 * (f 0).z + (cR 1 * (f 1).z + cR 2 * (f 2).z)⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [ipaExtract3, weightedDecomp, ipaLagrangeL, ipaLagrangeP, ipaLagrangeR, lagrangeDenom,
      Fin.sum_univ_three, add_assoc]

private theorem ipaBasisCommit_weightedDecomp {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 3, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j))
    (c : Fin 3 → F) :
    ipaBasisCommit gens (weightedDecomp c x w') =
      (∑ j : Fin 3, c j * 1) • round.R +
        (∑ j : Fin 3, c j * (x j).val ^ 2) • P +
        (∑ j : Fin 3, c j * ((x j).val ^ 2) ^ 2) • round.L := by
  let d (j : Fin 3) : IPABasisDecomp F (2 ^ (k + 1)) :=
    basisSMul (c j * (x j).val ^ 2) (ipaFoldDecomp (x j) (w' j))
  have hsum : weightedDecomp c x w' =
      ⟨fun i => ∑ j : Fin 3, (d j).a i,
        fun i => ∑ j : Fin 3, (d j).b i,
        ∑ j : Fin 3, (d j).z⟩ := rfl
  rw [hsum, ipaBasisCommit_sum]
  have hterm (j : Fin 3) :
      ipaBasisCommit gens (d j) =
        (c j * 1) • round.R + (c j * (x j).val ^ 2) • P +
          (c j * ((x j).val ^ 2) ^ 2) • round.L := by
    simp only [d, ipaBasisCommit_smul, ipaBasisCommit_foldDecomp, hw j, ipaFoldTarget, smul_add,
      smul_smul, Units.val_inv_eq_inv_val]
    have hxinv : (c j * (x j).val ^ 2) * ((x j).val⁻¹) ^ 2 = c j * 1 := by
      field_simp [(x j).ne_zero]
    rw [hxinv, show (c j * (x j).val ^ 2) * (x j).val ^ 2 = c j * ((x j).val ^ 2) ^ 2 by ring]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]

/-- Exact generator-basis reconstruction of `(L, P, R)` from three transcripts with distinct
squared challenges. -/
theorem ipaExtract3_spec {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (x : Fin 3 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 3 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 3, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    let ext := ipaExtract3 x w'
    ipaBasisCommit gens ext.L = round.L ∧
      ipaBasisCommit gens ext.P = P ∧
      ipaBasisCommit gens ext.R = round.R := by
  let y : Fin 3 → F := fun j => (x j).val ^ 2
  have hmul (r m : Fin 3) := ipaVandermonde3Inv_mul hx r m
  simp only [ipaVandermonde3Inv, ipaVandermonde3] at hmul
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp only [ipaExtract3] <;>
    rw [ipaBasisCommit_weightedDecomp gens P round x w' hw]
  · rw [hmul 2 0, hmul 2 1, hmul 2 2]; simp
  · rw [hmul 1 0, hmul 1 1, hmul 1 2]; simp
  · rw [hmul 0 0, hmul 0 1, hmul 0 2]; simp

private theorem poly_coeff_eq_zero_of_eval {F : Type*} [Field F] {n : ℕ}
    (c : Fin (n + 1) → F) {y : Fin (n + 1) → F} (hy : Pairwise (fun i j => y i ≠ y j))
    (hroots : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), c k * y j ^ k.val) = 0)
    (k : Fin (n + 1)) :
    c k = 0 := by
  let p : Polynomial F := ∑ m : Fin (n + 1), Polynomial.C (c m) * Polynomial.X ^ m.val
  have hdeg : p.natDegree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, Nat.lt_succ_iff]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ m.isLt)
  have hev (j : Fin (n + 1)) : p.eval (y j) = 0 := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hroots j]
  have hp : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (fun _ _ h => Classical.byContradiction fun hne => hy hne h) hev hdeg
  have hc := congrArg (fun q : Polynomial F => q.coeff k.val) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_eq_single k] at hc
  · simpa only [↓reduceIte] using hc
  · intro m _ hm
    rw [ite_eq_right fun h => hm (Fin.ext h.symm)]
  · exact fun hk => absurd (Finset.mem_univ _) hk

/-- Output of single-step extraction: either a valid witness `(a, b)` for `P` or a non-trivial
discrete-log relation among `gens`. -/
inductive IPAExtractResult {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (P : G) where
  | witness (w : IPAWitness F n) (hP : ipaCommit gens w = P)
  | relation (rel : DLRelation gens)

/-- Discrepancy decomposition `x^2 • dec.L + dec.P + x^{-2} • dec.R - ipaFoldDecomp x w'`. -/
@[expose] def ipaStepDiscrepancy {F : Type*} [Field F] {k : ℕ}
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fˣ) (w' : IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ (k + 1)) where
  a i := (x.val ^ 2 * dec.L.a i + (dec.P.a i + (x⁻¹ : Fˣ).val ^ 2 * dec.R.a i)) -
    (ipaFoldDecomp x w').a i
  b i := (x.val ^ 2 * dec.L.b i + (dec.P.b i + (x⁻¹ : Fˣ).val ^ 2 * dec.R.b i)) -
    (ipaFoldDecomp x w').b i
  z := (x.val ^ 2 * dec.L.z + (dec.P.z + (x⁻¹ : Fˣ).val ^ 2 * dec.R.z)) -
    (ipaFoldDecomp x w').z

private theorem ipaBasisCommit_stepDiscrepancy {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (dec : IPATripleDecomp F (2 ^ (k + 1)))
    (hL : ipaBasisCommit gens dec.L = round.L)
    (hP : ipaBasisCommit gens dec.P = P)
    (hR : ipaBasisCommit gens dec.R = round.R)
    (x : Fˣ) (w' : IPAWitness F (2 ^ k))
    (hw : ipaCommit (ipaFoldGenerators gens x) w' = ipaFoldTarget P round x) :
    ipaBasisCommit gens (ipaStepDiscrepancy dec x w') = 0 := by
  have heq : ipaStepDiscrepancy dec x w' =
      basisSub
        (basisAdd (basisSMul (x.val ^ 2) dec.L)
          (basisAdd dec.P (basisSMul ((x⁻¹ : Fˣ).val ^ 2) dec.R)))
        (ipaFoldDecomp x w') := rfl
  simp only [heq, ipaBasisCommit_sub, ipaBasisCommit_add, ipaBasisCommit_smul,
    ipaBasisCommit_foldDecomp, hL, hP, hR, hw, ipaFoldTarget]
  abel

private theorem scalar_fold_consistency {F : Type*} [Field F]
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (L₁ P₁ R₁ L₂ P₂ R₂ : F) (v : Fin 4 → F)
    (h₁ : ∀ m : Fin 4,
      (x m).val ^ 2 * L₁ + P₁ + ((x m)⁻¹ : Fˣ).val ^ 2 * R₁ = ((x m)⁻¹ : Fˣ).val * v m)
    (h₂ : ∀ m : Fin 4,
      (x m).val ^ 2 * L₂ + P₂ + ((x m)⁻¹ : Fˣ).val ^ 2 * R₂ = (x m).val * v m)
    (j : Fin 4) :
    v j = (x j).val * P₁ + ((x j)⁻¹ : Fˣ).val * P₂ := by
  have hroots (m : Fin 4) :
      ∑ k : Fin 4, ![-R₂, R₁ - P₂, P₁ - L₂, L₁] k * ((x m).val ^ 2) ^ k.val = 0 := by
    have hm1 := h₁ m
    have hm2 := h₂ m
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Units.val_inv_eq_inv_val] at hm1 hm2
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [(x m).ne_zero] at hm1 hm2 ⊢
    linear_combination (x m).val ^ 2 * hm1 - hm2
  have hL1 : L₁ = 0 := by simpa using poly_coeff_eq_zero_of_eval _ hx hroots 3
  have hR1 : R₁ = P₂ :=
    sub_eq_zero.mp (by simpa using poly_coeff_eq_zero_of_eval _ hx hroots 1)
  have hj1 := h₁ j
  rw [hL1, hR1] at hj1
  simp only [Units.val_inv_eq_inv_val] at hj1 ⊢
  field_simp [(x j).ne_zero] at hj1 ⊢
  linear_combination -hj1

private theorem foldWitness_of_all_discrepancy_zero {F : Type*} [Field F] {k : ℕ}
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hzero : ∀ j : Fin 4, ipaStepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩) (j : Fin 4) :
    w' j = ipaFoldWitness ⟨dec.P.a, dec.P.b⟩ (x j) := by
  ext i
  · refine scalar_fold_consistency x hx (leftHalf dec.L.a i) (leftHalf dec.P.a i)
      (leftHalf dec.R.a i) (rightHalf dec.L.a i) (rightHalf dec.P.a i)
      (rightHalf dec.R.a i) (fun m => (w' m).a i) (fun m => ?_) (fun m => ?_) j
    · have h := congrArg (fun d => d.a (leftIdx i)) (hzero m)
      simpa [ipaStepDiscrepancy, basisSub, basisAdd, basisSMul, ipaFoldDecomp, leftHalf,
        combineHalves_leftIdx, sub_eq_zero, add_assoc] using h
    · have h := congrArg (fun d => d.a (rightIdx i)) (hzero m)
      simpa [ipaStepDiscrepancy, basisSub, basisAdd, basisSMul, ipaFoldDecomp, rightHalf,
        combineHalves_rightIdx, sub_eq_zero, add_assoc] using h
  · simp only [ipaFoldWitness]
    rw [add_comm (((x j)⁻¹ : Fˣ).val * leftHalf dec.P.b i)]
    refine scalar_fold_consistency x hx (rightHalf dec.L.b i) (rightHalf dec.P.b i)
      (rightHalf dec.R.b i) (leftHalf dec.L.b i) (leftHalf dec.P.b i)
      (leftHalf dec.R.b i) (fun m => (w' m).b i) (fun m => ?_) (fun m => ?_) j
    · have h := congrArg (fun d => d.b (rightIdx i)) (hzero m)
      simpa [ipaStepDiscrepancy, basisSub, basisAdd, basisSMul, ipaFoldDecomp, rightHalf,
        combineHalves_rightIdx, sub_eq_zero, add_assoc] using h
    · have h := congrArg (fun d => d.b (leftIdx i)) (hzero m)
      simpa [ipaStepDiscrepancy, basisSub, basisAdd, basisSMul, ipaFoldDecomp, leftHalf,
        combineHalves_leftIdx, sub_eq_zero, add_assoc] using h

private theorem extract_witness_of_all_discrepancy_zero {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (hP : ipaBasisCommit gens dec.P = P)
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hzero : ∀ j : Fin 4, ipaStepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩) :
    ipaCommit gens ⟨dec.P.a, dec.P.b⟩ = P := by
  have hz_eq (j : Fin 3) :
      ∑ m : Fin 3, ![dec.R.z - dotProduct (rightHalf dec.P.a) (leftHalf dec.P.b),
          dec.P.z - dotProduct dec.P.a dec.P.b,
          dec.L.z - dotProduct (leftHalf dec.P.a) (rightHalf dec.P.b)] m *
        ((x j.castSucc).val ^ 2) ^ m.val = 0 := by
    have hz := congrArg IPABasisDecomp.z (hzero j.castSucc)
    simp only [ipaStepDiscrepancy, ipaFoldDecomp] at hz
    rw [foldWitness_of_all_discrepancy_zero dec x hx w' hzero j.castSucc,
      dotProduct_fold ⟨dec.P.a, dec.P.b⟩ (x j.castSucc)] at hz
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_inv_eq_inv_val] at hz ⊢
    field_simp [(x j.castSucc).ne_zero] at hz ⊢
    linear_combination hz
  have hy3 : Pairwise (fun i j : Fin 3 => (x i.castSucc).val ^ 2 ≠ (x j.castSucc).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  have hPz : dec.P.z = dotProduct dec.P.a dec.P.b :=
    sub_eq_zero.mp (by simpa using poly_coeff_eq_zero_of_eval _ hy3 hz_eq 1)
  simpa [ipaCommit, ipaBasisCommit, hPz] using hP

private def findNonzeroDiscrepancy {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    Option (Fin 4) :=
  (List.finRange 4).find? fun j =>
    decide ((ipaStepDiscrepancy dec (x j) (w' j)).a ≠ 0 ∨
      (ipaStepDiscrepancy dec (x j) (w' j)).b ≠ 0 ∨
      (ipaStepDiscrepancy dec (x j) (w' j)).z ≠ 0)

/-- Pure-scalar 4-transcript single-step IPA extractor returning either a folded-up witness `.inl w`
or a discrepancy basis decomposition `.inr δ`. -/
def ipaExtractStepScalar {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    IPAWitness F (2 ^ (k + 1)) ⊕ IPABasisDecomp F (2 ^ (k + 1)) :=
  let dec := ipaExtract3 (fun j : Fin 3 => x j.castSucc) (fun j => w' j.castSucc)
  match findNonzeroDiscrepancy dec x w' with
  | some j => .inr (ipaStepDiscrepancy dec (x j) (w' j))
  | none => .inl ⟨dec.P.a, dec.P.b⟩

/-- Explicit sequential `if`-branch unfolding of `ipaExtractStepScalar`. -/
theorem ipaExtractStepScalar_eq_ite {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    let dec := ipaExtract3 (fun j : Fin 3 => x j.castSucc) (fun j => w' j.castSucc)
    let δ (j : Fin 4) := ipaStepDiscrepancy dec (x j) (w' j)
    let nz (d : IPABasisDecomp F (2 ^ (k + 1))) := d.a ≠ 0 ∨ d.b ≠ 0 ∨ d.z ≠ 0
    ipaExtractStepScalar x w' =
      if nz (δ 0) then .inr (δ 0)
      else if nz (δ 1) then .inr (δ 1)
      else if nz (δ 2) then .inr (δ 2)
      else if nz (δ 3) then .inr (δ 3)
      else .inl ⟨dec.P.a, dec.P.b⟩ := by
  dsimp only [ipaExtractStepScalar, findNonzeroDiscrepancy]
  rw [show List.finRange 4 = [0, 1, 2, 3] by decide]
  simp only [List.find?_cons, List.find?_nil]
  split_ifs with h0 h1 h2 h3
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]

/-- Witness-branch specification for `ipaExtractStepScalar`. -/
theorem ipaExtractStepScalar_witness_spec {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (round : IPARound G) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j))
    {w : IPAWitness F (2 ^ (k + 1))}
    (hext : ipaExtractStepScalar x w' = .inl w) :
    ipaCommit gens w = P ∧ ∀ j : Fin 4, w' j = ipaFoldWitness w (x j) := by
  let x3 : Fin 3 → Fˣ := fun j => x j.castSucc
  let dec := ipaExtract3 x3 (fun j => w' j.castSucc)
  dsimp only [ipaExtractStepScalar] at hext
  cases hfind : findNonzeroDiscrepancy dec x w' with
  | some j => rw [hfind] at hext; cases hext
  | none =>
    rw [hfind] at hext
    cases hext
    have hx3 : Pairwise (fun i j : Fin 3 => (x3 i).val ^ 2 ≠ (x3 j).val ^ 2) :=
      fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
    obtain ⟨_, hP, _⟩ := ipaExtract3_spec gens P round x3 hx3
      (fun j => w' j.castSucc) (fun j => hw j.castSucc)
    have hnone : ∀ j : Fin 4, ipaStepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩ := by
      intro j
      have hfalse := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp only [decide_eq_true_eq, not_or, not_not] at hfalse
      obtain ⟨ha, hb, hz⟩ := hfalse
      exact IPABasisDecomp.ext ha hb hz
    exact ⟨extract_witness_of_all_discrepancy_zero gens P dec hP x hx w' hnone,
      foldWitness_of_all_discrepancy_zero dec x hx w' hnone⟩

/-- Relation-branch specification for `ipaExtractStepScalar`. -/
theorem ipaExtractStepScalar_relation_spec {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (round : IPARound G) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j))
    {δ : IPABasisDecomp F (2 ^ (k + 1))}
    (hext : ipaExtractStepScalar x w' = .inr δ) :
    ((∃ i, δ.a i ≠ 0) ∨ (∃ i, δ.b i ≠ 0) ∨ δ.z ≠ 0) ∧ ipaBasisCommit gens δ = 0 := by
  let x3 : Fin 3 → Fˣ := fun j => x j.castSucc
  let dec := ipaExtract3 x3 (fun j => w' j.castSucc)
  dsimp only [ipaExtractStepScalar] at hext
  cases hfind : findNonzeroDiscrepancy dec x w' with
  | none => rw [hfind] at hext; cases hext
  | some j =>
    rw [hfind] at hext
    cases hext
    have hx3 : Pairwise (fun i j : Fin 3 => (x3 i).val ^ 2 ≠ (x3 j).val ^ 2) :=
      fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
    obtain ⟨hL, hP, hR⟩ := ipaExtract3_spec gens P round x3 hx3
      (fun m => w' m.castSucc) (fun m => hw m.castSucc)
    have hsat : (ipaStepDiscrepancy dec (x j) (w' j)).a ≠ 0 ∨
        (ipaStepDiscrepancy dec (x j) (w' j)).b ≠ 0 ∨
        (ipaStepDiscrepancy dec (x j) (w' j)).z ≠ 0 := by
      simpa only [decide_eq_true_eq] using List.find?_some hfind
    refine ⟨?_, ipaBasisCommit_stepDiscrepancy gens P round dec hL hP hR (x j) (w' j) (hw j)⟩
    rcases hsat with ha | hb | hz
    · exact Or.inl (Function.ne_iff.mp ha)
    · exact Or.inr (Or.inl (Function.ne_iff.mp hb))
    · exact Or.inr (Or.inr hz)

/-- Single-step algebraic Bulletproofs extractor: given commitment `P`, round message `round`,
four nonzero challenges `x : Fin 4 → Fˣ` with pairwise distinct squares `x_i ^ 2 ≠ x_j ^ 2`, and
valid folded openings `w' : Fin 4 → IPAWitness F (2 ^ k)`, returns either a valid opening
`w : IPAWitness F (2 ^ (k + 1))` of `P` (including exact inner product) or an explicit nontrivial
discrete-log relation among `gens`. -/
def ipaExtractStep {F G : Type*} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    IPAExtractResult gens P :=
  match hext : ipaExtractStepScalar x w' with
  | .inl w => IPAExtractResult.witness w
      (ipaExtractStepScalar_witness_spec gens P round x hx w' hw hext).1
  | .inr δ =>
    let h := ipaExtractStepScalar_relation_spec gens P round x hx w' hw hext
    IPAExtractResult.relation ⟨δ, h.1, h.2⟩

private theorem foldDecomp_ipaFoldWitness {F : Type*} [Field F] {k : ℕ}
    (w : IPAWitness F (2 ^ (k + 1))) (u : Fˣ) :
    ipaFoldDecomp u (ipaFoldWitness w u) =
      basisAdd
        (basisSMul (u.val ^ 2)
          ⟨combineHalves 0 (leftHalf w.a), combineHalves (rightHalf w.b) 0,
            dotProduct (leftHalf w.a) (rightHalf w.b)⟩)
        (basisAdd ⟨w.a, w.b, dotProduct w.a w.b⟩
          (basisSMul ((u⁻¹ : Fˣ).val ^ 2)
            ⟨combineHalves (rightHalf w.a) 0, combineHalves 0 (leftHalf w.b),
              dotProduct (rightHalf w.a) (leftHalf w.b)⟩)) := by
  ext j
  · rcases (splitPowTwoEquiv k).surjective j with ⟨i | i, rfl⟩
    · simp only [splitPowTwoEquiv, Equiv.coe_fn_mk, Sum.elim_inl, ipaFoldDecomp, ipaFoldWitness,
        basisAdd, basisSMul, combineHalves_leftIdx, leftHalf, rightHalf, Pi.zero_apply,
        mul_zero, zero_add, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]
    · simp only [splitPowTwoEquiv, Equiv.coe_fn_mk, Sum.elim_inr, ipaFoldDecomp, ipaFoldWitness,
        basisAdd, basisSMul, combineHalves_rightIdx, leftHalf, rightHalf, Pi.zero_apply,
        mul_zero, add_zero, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]
  · rcases (splitPowTwoEquiv k).surjective j with ⟨i | i, rfl⟩
    · simp only [splitPowTwoEquiv, Equiv.coe_fn_mk, Sum.elim_inl, ipaFoldDecomp, ipaFoldWitness,
        basisAdd, basisSMul, combineHalves_leftIdx, leftHalf, rightHalf, Pi.zero_apply,
        mul_zero, add_zero, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]; ring
    · simp only [splitPowTwoEquiv, Equiv.coe_fn_mk, Sum.elim_inr, ipaFoldDecomp, ipaFoldWitness,
        basisAdd, basisSMul, combineHalves_rightIdx, leftHalf, rightHalf, Pi.zero_apply,
        mul_zero, zero_add, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]; ring
  · simp only [ipaFoldDecomp, basisAdd, basisSMul, dotProduct_fold, add_assoc]

private theorem weightedDecomp_ipaFoldWitness {F : Type*} [Field F] {k : ℕ}
    (w : IPAWitness F (2 ^ (k + 1))) (x3 : Fin 3 → Fˣ) (c : Fin 3 → F) :
    weightedDecomp c x3 (fun j => ipaFoldWitness w (x3 j)) =
      basisAdd
        (basisSMul (∑ j : Fin 3, c j * ((x3 j).val ^ 2) ^ 2)
          ⟨combineHalves 0 (leftHalf w.a), combineHalves (rightHalf w.b) 0,
            dotProduct (leftHalf w.a) (rightHalf w.b)⟩)
        (basisAdd
          (basisSMul (∑ j : Fin 3, c j * (x3 j).val ^ 2) ⟨w.a, w.b, dotProduct w.a w.b⟩)
          (basisSMul (∑ j : Fin 3, c j * 1)
            ⟨combineHalves (rightHalf w.a) 0, combineHalves 0 (leftHalf w.b),
              dotProduct (rightHalf w.a) (leftHalf w.b)⟩)) := by
  let d (j : Fin 3) : IPABasisDecomp F (2 ^ (k + 1)) :=
    basisSMul (c j * (x3 j).val ^ 2) (ipaFoldDecomp (x3 j) (ipaFoldWitness w (x3 j)))
  have hsum : weightedDecomp c x3 (fun j => ipaFoldWitness w (x3 j)) =
      ⟨fun i => ∑ j : Fin 3, (d j).a i,
        fun i => ∑ j : Fin 3, (d j).b i,
        ∑ j : Fin 3, (d j).z⟩ := rfl
  have hterm (j : Fin 3) :
      d j =
        basisAdd
          (basisSMul (c j * ((x3 j).val ^ 2) ^ 2)
            ⟨combineHalves 0 (leftHalf w.a), combineHalves (rightHalf w.b) 0,
              dotProduct (leftHalf w.a) (rightHalf w.b)⟩)
          (basisAdd
            (basisSMul (c j * (x3 j).val ^ 2) ⟨w.a, w.b, dotProduct w.a w.b⟩)
            (basisSMul (c j * 1)
              ⟨combineHalves (rightHalf w.a) 0, combineHalves 0 (leftHalf w.b),
                dotProduct (rightHalf w.a) (leftHalf w.b)⟩)) := by
    dsimp only [d]
    rw [foldDecomp_ipaFoldWitness]
    ext i <;> simp only [basisSMul, basisAdd, Units.val_inv_eq_inv_val] <;>
      field_simp [(x3 j).ne_zero]
  rw [hsum]
  simp_rw [hterm]
  ext <;> simp only [basisAdd, basisSMul, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- When every folded witness `w' j` is honestly formed as `ipaFoldWitness w (x j)`,
`ipaExtractStepScalar` returns `.inl w`. -/
theorem ipaExtractStepScalar_of_foldWitness {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w : IPAWitness F (2 ^ (k + 1))) (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw' : ∀ j : Fin 4, w' j = ipaFoldWitness w (x j)) :
    ipaExtractStepScalar x w' = .inl w := by
  let x3 : Fin 3 → Fˣ := fun j => x j.castSucc
  have hx3 : Pairwise (fun i j : Fin 3 => (x3 i).val ^ 2 ≠ (x3 j).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  let L₀ : IPABasisDecomp F (2 ^ (k + 1)) :=
    ⟨combineHalves 0 (leftHalf w.a), combineHalves (rightHalf w.b) 0,
      dotProduct (leftHalf w.a) (rightHalf w.b)⟩
  let P₀ : IPABasisDecomp F (2 ^ (k + 1)) := ⟨w.a, w.b, dotProduct w.a w.b⟩
  let R₀ : IPABasisDecomp F (2 ^ (k + 1)) :=
    ⟨combineHalves (rightHalf w.a) 0, combineHalves 0 (leftHalf w.b),
      dotProduct (rightHalf w.a) (leftHalf w.b)⟩
  have hfun : (fun j : Fin 3 => w' j.castSucc) = fun j => ipaFoldWitness w (x3 j) :=
    funext fun j => hw' j.castSucc
  let dec := ipaExtract3 x3 (fun j => w' j.castSucc)
  have hmul (r m : Fin 3) := ipaVandermonde3Inv_mul hx3 r m
  simp only [ipaVandermonde3Inv, ipaVandermonde3] at hmul
  have hL : dec.L = L₀ := by
    dsimp only [dec, ipaExtract3]
    rw [hfun, weightedDecomp_ipaFoldWitness, hmul 2 0, hmul 2 1, hmul 2 2]
    ext i <;> simp [L₀, basisAdd, basisSMul]
  have hP0 : dec.P = P₀ := by
    dsimp only [dec, ipaExtract3]
    rw [hfun, weightedDecomp_ipaFoldWitness, hmul 1 0, hmul 1 1, hmul 1 2]
    ext i <;> simp [P₀, basisAdd, basisSMul]
  have hR : dec.R = R₀ := by
    dsimp only [dec, ipaExtract3]
    rw [hfun, weightedDecomp_ipaFoldWitness, hmul 0 0, hmul 0 1, hmul 0 2]
    ext i <;> simp [R₀, basisAdd, basisSMul]
  have hzero (j : Fin 4) : ipaStepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩ := by
    rw [ipaStepDiscrepancy, hL, hP0, hR, hw' j, foldDecomp_ipaFoldWitness]
    ext <;> simp only [basisAdd, basisSMul, L₀, P₀, R₀, Pi.zero_apply, sub_self]
  have hfind : findNonzeroDiscrepancy dec x w' = none :=
    List.find?_eq_none.mpr fun j _ => by simp [hzero j]
  dsimp only [ipaExtractStepScalar]
  rw [hfind, hP0]

/-- When every folded witness `w' j` is honestly formed as `ipaFoldWitness w (x j)`,
`ipaExtractStep` returns `.witness w hP`. -/
theorem ipaExtractStep_of_foldWitness {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (round : IPARound G) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w : IPAWitness F (2 ^ (k + 1))) (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw' : ∀ j : Fin 4, w' j = ipaFoldWitness w (x j))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    ∃ hP, ipaExtractStep gens P round x hx w' hw = .witness w hP := by
  have hsc := ipaExtractStepScalar_of_foldWitness x hx w w' hw'
  have hP := (ipaExtractStepScalar_witness_spec gens P round x hx w' hw hsc).1
  refine ⟨hP, ?_⟩
  dsimp only [ipaExtractStep]
  split
  · next w₁ hext =>
    have hw1 : w₁ = w := Sum.inl.inj (hext.symm.trans hsc)
    subst hw1
    rfl
  · next δ hext =>
    have hcontra := hext.symm.trans hsc
    cases hcontra

/-- Whenever `ipaExtractStep` returns `.witness w hP`, `w` folds to every transcript `w' j`. -/
theorem foldWitness_of_ipaExtractStep_eq_witness {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} {gens : IPAGens F G (2 ^ (k + 1))} {P : G}
    {round : IPARound G} {x : Fin 4 → Fˣ}
    {hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)}
    {w' : Fin 4 → IPAWitness F (2 ^ k)}
    {hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)}
    {w : IPAWitness F (2 ^ (k + 1))} {hP : ipaCommit gens w = P}
    (hext : ipaExtractStep gens P round x hx w' hw = .witness w hP) :
    ∀ j : Fin 4, w' j = ipaFoldWitness w (x j) := by
  dsimp only [ipaExtractStep] at hext
  split at hext
  · next w₁ hsc =>
    cases hext
    exact (ipaExtractStepScalar_witness_spec gens P round x hx w' hw hsc).2
  · cases hext

end Extraction

section TreeExtraction

/-- A `4 ^ k`-leaf tree of IPA transcripts for `k` halving rounds. A node carries one round's
cross terms `(L, R)` and four nonzero challenges with pairwise distinct squares, each with a
subtree for the remaining rounds; a leaf carries the final scalars `(a, b)` at dimension `1`. -/
inductive IPATree (F G : Type*) [Field F] : ℕ → Type _ where
  /-- Final scalars at dimension `2 ^ 0 = 1`. -/
  | leaf (finalA finalB : F) : IPATree F G 0
  /-- One round's cross terms, four challenges with pairwise distinct squares, and the four
  subtrees answering them. -/
  | node {k : ℕ} (round : IPARound G) (x : Fin 4 → Fˣ)
      (hx : Pairwise fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2)
      (children : Fin 4 → IPATree F G k) : IPATree F G (k + 1)

/-- Every root-to-leaf transcript of the tree is accepted for target `P` under `gens`: each
subtree is accepted for the folded generators and folded target of its challenge. -/
@[expose] def IPATree.Accepts {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    {k : ℕ} → IPATree F G k → IPAGens F G (2 ^ k) → G → Prop
  | _, .leaf a b, gens, P => ipaCommit gens ⟨fun _ => a, fun _ => b⟩ = P
  | _, .node round x _ children, gens, P =>
    ∀ i, (children i).Accepts (ipaFoldGenerators gens (x i)) (ipaFoldTarget P round (x i))

/-- Lift a non-trivial relation among the folded generators `ipaFoldGenerators gens x` to one
among `gens`: a coefficient `c` on a folded generator becomes `x⁻¹ * c` and `x * c` (`g`) or
`x * c` and `x⁻¹ * c` (`h`) on its two halves, and the `u`-coefficient is unchanged. -/
@[expose] def DLRelation.ofFold {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    {gens : IPAGens F G (2 ^ (k + 1))} {x : Fˣ} (rel : DLRelation (ipaFoldGenerators gens x)) :
    DLRelation gens where
  coeffs := ⟨(ipaFoldDecomp x ⟨rel.coeffs.a, rel.coeffs.b⟩).a,
    (ipaFoldDecomp x ⟨rel.coeffs.a, rel.coeffs.b⟩).b, rel.coeffs.z⟩
  nontrivial := by
    rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hz
    · exact Or.inl ⟨leftIdx i, by simpa [ipaFoldDecomp, combineHalves_leftIdx] using hi⟩
    · exact Or.inr (Or.inl ⟨leftIdx i, by simpa [ipaFoldDecomp, combineHalves_leftIdx] using hi⟩)
    · exact Or.inr (Or.inr hz)
  sum_eq_zero := by exact (ipaBasisCommit_unfold gens x _ _).trans rel.sum_eq_zero

/-- Recursive algebraic tree extractor (an algebraic step towards multi-round knowledge soundness,
which is tracked in #12979): from an accepting `4 ^ k`-leaf transcript tree, returns either an
opening `w` of `P` under `gens` (with exact inner product) or a non-trivial relation among `gens`.
Each node first extracts its four subtrees; a relation from any subtree is lifted by
`DLRelation.ofFold`, and four openings are combined by `ipaExtractStep`. -/
def IPATree.extract {F G : Type*} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G] :
    {k : ℕ} → (t : IPATree F G k) → (gens : IPAGens F G (2 ^ k)) → (P : G) →
      t.Accepts gens P → IPAExtractResult gens P
  | _, .leaf a b, _, _, h => .witness ⟨fun _ => a, fun _ => b⟩ h
  | _, .node round x hx children, gens, P, h =>
    match (children 0).extract _ _ (h 0), (children 1).extract _ _ (h 1),
        (children 2).extract _ _ (h 2), (children 3).extract _ _ (h 3) with
    | .relation r, _, _, _ => .relation r.ofFold
    | _, .relation r, _, _ => .relation r.ofFold
    | _, _, .relation r, _ => .relation r.ofFold
    | _, _, _, .relation r => .relation r.ofFold
    | .witness w₀ h₀, .witness w₁ h₁, .witness w₂ h₂, .witness w₃ h₃ =>
      ipaExtractStep gens P round x hx ![w₀, w₁, w₂, w₃] fun j => by
        fin_cases j
        exacts [h₀, h₁, h₂, h₃]

end TreeExtraction

end Cslib.Crypto.Protocols.BulletproofIPA
