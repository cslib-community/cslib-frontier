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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebraic Bulletproofs Inner-Product Argument (IPA) Folding and Extraction

Formalizes the halving inner-product argument (IPA) of Bünz, Bootle, Boneh, Poelstra, Wuille, and
Maxwell (*Bulletproofs: Short Proofs for Confidential Transactions and More*, IEEE S&P 2018, §3,
Protocol 2; building on Bootle et al., EUROCRYPT 2016) over any field `F` and `F`-module `G`, with
vector lengths indexed by powers of two `2 ^ k`.

A Pedersen-style vector commitment (`[Pedersen1991]`) to witness vectors `a, b : Fin n → F` under
generators `g, h : Fin n → G` and binding base `u : G` is defined by
`ipaCommit gens ⟨a, b⟩ = ∑ i, a i • gens.g i + ∑ i, b i • gens.h i + ipaInner a b • gens.u`.

## Main definitions

* `IPAGens`, `IPAWitness`, `ipaInner`, `ipaCommit`: vector generators, witnesses, and commitments.
* `IPARound`, `ipaCrossTerms`, `ipaFoldGenerators`, `ipaFoldWitness`, `ipaFoldTarget`: single
  halving step from dimension `2 ^ (k + 1)` to `2 ^ k` on nonzero challenge `x : Fˣ`.
* `IPAProof`, `ipaProve`, `ipaVerify`, `IPAVerifies`: `k`-round recursive IPA prover and verifier.
* `IPABasisDecomp`, `DLRelation`, `ipaVandermonde3`, `ipaVandermonde3Inv`, `ipaExtract3`:
  explicit `3 × 3` Vandermonde inversion expressing `(L, P, R)` in the generator basis `(g, h, u)`
  from three nonzero challenges with distinct squares.
* `IPAExtractResult`, `ipaExtractStep`: single-step algebraic extractor from four nonzero
  challenges with pairwise distinct squares, yielding either a valid opening of `P` (including exact
  inner product) or an explicit nontrivial discrete-log relation among `(g, h, u)`.

## Main results

* `ipaCommit_fold`: exact single-round folding identity
  `ipaCommit (ipaFoldGenerators gens x) (ipaFoldWitness w x) = ipaFoldTarget P round x`.
* `ipaVerifies_ipaProve`, `ipaVerify_ipaProve_eq_true`: recursive completeness for all depths `k`
  and all nonzero challenges `xs : Fin k → Fˣ`.
* `ipaVandermonde3Inv_mul`: exact `3 × 3` inverse identity for pairwise distinct squared challenges.
* `ipaExtract3_spec`: exact generator-basis reconstruction of `(L, P, R)` from three transcripts.
* `ipaExtractStep`: constructive witness-or-relation extraction from four transcripts.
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

/-- Equivalence splitting `Fin (2 ^ (k + 1))` into left and right halves of length `2 ^ k`. -/
@[expose] def splitPowTwoEquiv (k : ℕ) : (Fin (2 ^ k) ⊕ Fin (2 ^ k)) ≃ Fin (2 ^ (k + 1)) where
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

/-- Concatenate left and right length-`2 ^ k` halves into a length-`2 ^ (k + 1)` vector. -/
@[expose] def combineHalves {k : ℕ} {α : Type*} (l r : Fin (2 ^ k) → α) :
    Fin (2 ^ (k + 1)) → α :=
  fun j =>
    if h : j.val < 2 ^ k then l ⟨j.val, h⟩
    else r ⟨j.val - 2 ^ k, by
      have hj : j.val < 2 ^ k + 2 ^ k := by
        rw [← Nat.mul_two, ← Nat.pow_succ]
        exact j.isLt
      omega⟩

@[simp] theorem leftHalf_combineHalves {k : ℕ} {α : Type*} (l r : Fin (2 ^ k) → α) :
    leftHalf (combineHalves l r) = l := by
  funext i
  simp [leftHalf, combineHalves, leftIdx, i.isLt]

@[simp] theorem rightHalf_combineHalves {k : ℕ} {α : Type*} (l r : Fin (2 ^ k) → α) :
    rightHalf (combineHalves l r) = r := by
  funext i
  have hnot : ¬ (2 ^ k + i.val < 2 ^ k) := by omega
  simp [rightHalf, combineHalves, rightIdx, hnot]

@[simp] theorem combineHalves_leftHalf_rightHalf {k : ℕ} {α : Type*}
    (v : Fin (2 ^ (k + 1)) → α) :
    combineHalves (leftHalf v) (rightHalf v) = v := by
  funext j
  by_cases h : j.val < 2 ^ k
  · simp [combineHalves, leftHalf, leftIdx, h]
  · simp only [combineHalves, rightHalf, rightIdx, h, ↓reduceDIte]
    exact congrArg v (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)))

/-- Sum over `Fin (2 ^ (k + 1))` splits into the sum over `leftIdx` plus `rightIdx`. -/
theorem sum_pow_two_succ {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Fin (2 ^ (k + 1)) → M) :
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
  /-- Generator for the inner-product scalar `⟨a, b⟩`. -/
  u : G

/-- Witness pair `(a, b)` of length `n`. -/
@[ext] structure IPAWitness (F : Type*) (n : ℕ) where
  /-- Left witness vector. -/
  a : Fin n → F
  /-- Right witness vector. -/
  b : Fin n → F
  deriving DecidableEq

/-- Inner product `∑ i, a i * b i` of two `Fin n → F` vectors. -/
@[expose] def ipaInner {F : Type*} [CommSemiring F] {n : ℕ} (a b : Fin n → F) : F :=
  ∑ i : Fin n, a i * b i

/-- Combined Pedersen vector commitment `∑ a_i • g_i + ∑ b_i • h_i + ⟨a, b⟩ • u`. -/
@[expose] def ipaCommit {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (w : IPAWitness F n) : G :=
  (∑ i : Fin n, w.a i • gens.g i) + (∑ i : Fin n, w.b i • gens.h i) + ipaInner w.a w.b • gens.u

theorem ipaInner_split {F : Type*} [CommSemiring F] {k : ℕ}
    (a b : Fin (2 ^ (k + 1)) → F) :
    ipaInner a b = ipaInner (leftHalf a) (leftHalf b) + ipaInner (rightHalf a) (rightHalf b) := by
  exact sum_pow_two_succ fun i => a i * b i

end Commitments

section Folding

/-- One round's cross-term commitments `(L, R)`. -/
@[ext] structure IPARound (G : Type*) where
  /-- Cross-term commitment scaled by `x ^ 2`. -/
  L : G
  /-- Cross-term commitment scaled by `x⁻¹ ^ 2`. -/
  R : G
  deriving DecidableEq

/-- Left cross-term commitment `L = ⟨a_L, g_R⟩ + ⟨b_R, h_L⟩ + ⟨a_L, b_R⟩ • u`. -/
@[expose] def ipaCrossL {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) : G :=
  (∑ i : Fin (2 ^ k), leftHalf w.a i • rightHalf gens.g i) +
    (∑ i : Fin (2 ^ k), rightHalf w.b i • leftHalf gens.h i) +
    ipaInner (leftHalf w.a) (rightHalf w.b) • gens.u

/-- Right cross-term commitment `R = ⟨a_R, g_L⟩ + ⟨b_L, h_R⟩ + ⟨a_R, b_L⟩ • u`. -/
@[expose] def ipaCrossR {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) : G :=
  (∑ i : Fin (2 ^ k), rightHalf w.a i • leftHalf gens.g i) +
    (∑ i : Fin (2 ^ k), leftHalf w.b i • rightHalf gens.h i) +
    ipaInner (rightHalf w.a) (leftHalf w.b) • gens.u

/-- Prover cross-term message `(L, R)` for one halving step. -/
@[expose] def ipaCrossTerms {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) :
    IPARound G :=
  ⟨ipaCrossL gens w, ipaCrossR gens w⟩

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

private theorem smul_sum_g_fold {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    (∑ i : Fin (2 ^ k), (ipaFoldWitness w x).a i • (ipaFoldGenerators gens x).g i) =
      (x.val ^ 2) • (∑ i : Fin (2 ^ k), leftHalf w.a i • rightHalf gens.g i) +
        (∑ i : Fin (2 ^ (k + 1)), w.a i • gens.g i) +
        ((x⁻¹ : Fˣ).val ^ 2) • (∑ i : Fin (2 ^ k), rightHalf w.a i • leftHalf gens.g i) := by
  have hx1 : x.val * (x⁻¹ : Fˣ).val = 1 := Units.mul_inv x
  have hx2 : (x⁻¹ : Fˣ).val * x.val = 1 := Units.inv_mul x
  have hterm (i : Fin (2 ^ k)) :
      (ipaFoldWitness w x).a i • (ipaFoldGenerators gens x).g i =
        (x.val ^ 2) • (leftHalf w.a i • rightHalf gens.g i) +
          (leftHalf w.a i • leftHalf gens.g i + rightHalf w.a i • rightHalf gens.g i) +
          ((x⁻¹ : Fˣ).val ^ 2) • (rightHalf w.a i • leftHalf gens.g i) := by
    simp only [ipaFoldWitness, ipaFoldGenerators, smul_add, smul_smul, add_mul, add_smul]
    have c1 : (x.val * leftHalf w.a i) * (x⁻¹ : Fˣ).val = leftHalf w.a i := by
      calc (x.val * leftHalf w.a i) * (x⁻¹ : Fˣ).val
          = (x.val * (x⁻¹ : Fˣ).val) * leftHalf w.a i := by ring
        _ = leftHalf w.a i := by rw [hx1, one_mul]
    have c2 : (x.val * leftHalf w.a i) * x.val = (x.val ^ 2) * leftHalf w.a i := by ring
    have c3 : ((x⁻¹ : Fˣ).val * rightHalf w.a i) * (x⁻¹ : Fˣ).val =
        ((x⁻¹ : Fˣ).val ^ 2) * rightHalf w.a i := by ring
    have c4 : ((x⁻¹ : Fˣ).val * rightHalf w.a i) * x.val = rightHalf w.a i := by
      calc ((x⁻¹ : Fˣ).val * rightHalf w.a i) * x.val
          = ((x⁻¹ : Fˣ).val * x.val) * rightHalf w.a i := by ring
        _ = rightHalf w.a i := by rw [hx2, one_mul]
    rw [c1, c2, c3, c4]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_pow_two_succ (fun i => w.a i • gens.g i)]
  rfl

private theorem smul_sum_h_fold {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    (∑ i : Fin (2 ^ k), (ipaFoldWitness w x).b i • (ipaFoldGenerators gens x).h i) =
      (x.val ^ 2) • (∑ i : Fin (2 ^ k), rightHalf w.b i • leftHalf gens.h i) +
        (∑ i : Fin (2 ^ (k + 1)), w.b i • gens.h i) +
        ((x⁻¹ : Fˣ).val ^ 2) • (∑ i : Fin (2 ^ k), leftHalf w.b i • rightHalf gens.h i) := by
  have hx1 : x.val * (x⁻¹ : Fˣ).val = 1 := Units.mul_inv x
  have hx2 : (x⁻¹ : Fˣ).val * x.val = 1 := Units.inv_mul x
  have hterm (i : Fin (2 ^ k)) :
      (ipaFoldWitness w x).b i • (ipaFoldGenerators gens x).h i =
        (x.val ^ 2) • (rightHalf w.b i • leftHalf gens.h i) +
          (leftHalf w.b i • leftHalf gens.h i + rightHalf w.b i • rightHalf gens.h i) +
          ((x⁻¹ : Fˣ).val ^ 2) • (leftHalf w.b i • rightHalf gens.h i) := by
    simp only [ipaFoldWitness, ipaFoldGenerators, smul_add, smul_smul, add_mul, add_smul]
    have c1 : ((x⁻¹ : Fˣ).val * leftHalf w.b i) * x.val = leftHalf w.b i := by
      calc ((x⁻¹ : Fˣ).val * leftHalf w.b i) * x.val
          = ((x⁻¹ : Fˣ).val * x.val) * leftHalf w.b i := by ring
        _ = leftHalf w.b i := by rw [hx2, one_mul]
    have c2 : ((x⁻¹ : Fˣ).val * leftHalf w.b i) * (x⁻¹ : Fˣ).val =
        ((x⁻¹ : Fˣ).val ^ 2) * leftHalf w.b i := by ring
    have c3 : (x.val * rightHalf w.b i) * x.val = (x.val ^ 2) * rightHalf w.b i := by ring
    have c4 : (x.val * rightHalf w.b i) * (x⁻¹ : Fˣ).val = rightHalf w.b i := by
      calc (x.val * rightHalf w.b i) * (x⁻¹ : Fˣ).val
          = (x.val * (x⁻¹ : Fˣ).val) * rightHalf w.b i := by ring
        _ = rightHalf w.b i := by rw [hx1, one_mul]
    rw [c1, c2, c3, c4]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_pow_two_succ (fun i => w.b i • gens.h i)]
  rfl

private theorem ipaInner_fold {F : Type*} [Field F] {k : ℕ}
    (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    ipaInner (ipaFoldWitness w x).a (ipaFoldWitness w x).b =
      (x.val ^ 2) * ipaInner (leftHalf w.a) (rightHalf w.b) +
        ipaInner w.a w.b +
        ((x⁻¹ : Fˣ).val ^ 2) * ipaInner (rightHalf w.a) (leftHalf w.b) := by
  have hx1 : x.val * (x⁻¹ : Fˣ).val = 1 := Units.mul_inv x
  have hterm (i : Fin (2 ^ k)) :
      (ipaFoldWitness w x).a i * (ipaFoldWitness w x).b i =
        (x.val ^ 2) * (leftHalf w.a i * rightHalf w.b i) +
          (leftHalf w.a i * leftHalf w.b i + rightHalf w.a i * rightHalf w.b i) +
          ((x⁻¹ : Fˣ).val ^ 2) * (rightHalf w.a i * leftHalf w.b i) := by
    simp only [ipaFoldWitness]
    have heq :
        (x.val * leftHalf w.a i + (x⁻¹ : Fˣ).val * rightHalf w.a i) *
            ((x⁻¹ : Fˣ).val * leftHalf w.b i + x.val * rightHalf w.b i) =
          (x.val ^ 2) * (leftHalf w.a i * rightHalf w.b i) +
            (x.val * (x⁻¹ : Fˣ).val) *
              (leftHalf w.a i * leftHalf w.b i + rightHalf w.a i * rightHalf w.b i) +
            ((x⁻¹ : Fˣ).val ^ 2) * (rightHalf w.a i * leftHalf w.b i) := by
      ring
    rw [heq, hx1, one_mul]
  simp only [ipaInner]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [leftHalf, rightHalf]
  rw [← sum_pow_two_succ (fun i => w.a i * w.b i)]

/-- Exact single-round Bulletproofs IPA folding identity: folding generators and witness vectors on
challenge `x : Fˣ` yields commitment `(x.val ^ 2) • L + P + ((x⁻¹).val ^ 2) • R`. -/
theorem ipaCommit_fold {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (w : IPAWitness F (2 ^ (k + 1))) (x : Fˣ) :
    ipaCommit (ipaFoldGenerators gens x) (ipaFoldWitness w x) =
      ipaFoldTarget (ipaCommit gens w) (ipaCrossTerms gens w) x := by
  simp only [ipaCommit, ipaFoldTarget, ipaCrossTerms, ipaCrossL, ipaCrossR, smul_add]
  rw [smul_sum_g_fold, smul_sum_h_fold, ipaInner_fold]
  simp only [ipaFoldGenerators, add_smul, smul_smul]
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

/-- Componentwise sum of two generator-basis decompositions. -/
@[expose] def basisAdd {F : Type*} [Add F] {n : ℕ}
    (d₁ d₂ : IPABasisDecomp F n) : IPABasisDecomp F n where
  a i := d₁.a i + d₂.a i
  b i := d₁.b i + d₂.b i
  z := d₁.z + d₂.z

/-- Componentwise difference of two generator-basis decompositions. -/
@[expose] def basisSub {F : Type*} [Sub F] {n : ℕ}
    (d₁ d₂ : IPABasisDecomp F n) : IPABasisDecomp F n where
  a i := d₁.a i - d₂.a i
  b i := d₁.b i - d₂.b i
  z := d₁.z - d₂.z

/-- Scalar multiple of a generator-basis decomposition. -/
@[expose] def basisSMul {F : Type*} [Mul F] {n : ℕ}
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

/-- Embed a folded witness `w'` under challenge `x : Fˣ` into the un-folded generator basis. -/
@[expose] def foldDecomp {F : Type*} [Field F] {k : ℕ}
    (x : Fˣ) (w' : IPAWitness F (2 ^ k)) : IPABasisDecomp F (2 ^ (k + 1)) where
  a := combineHalves (fun i => (x⁻¹ : Fˣ).val * w'.a i) (fun i => x.val * w'.a i)
  b := combineHalves (fun i => x.val * w'.b i) (fun i => (x⁻¹ : Fˣ).val * w'.b i)
  z := ipaInner w'.a w'.b

theorem ipaBasisCommit_foldDecomp {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) (w' : IPAWitness F (2 ^ k)) :
    ipaBasisCommit gens (foldDecomp x w') = ipaCommit (ipaFoldGenerators gens x) w' := by
  simp only [ipaBasisCommit, foldDecomp, ipaCommit, ipaFoldGenerators, smul_add,
    smul_smul, Finset.sum_add_distrib]
  rw [sum_pow_two_succ (fun j => combineHalves (fun i => (x⁻¹ : Fˣ).val * w'.a i)
      (fun i => x.val * w'.a i) j • gens.g j)]
  rw [sum_pow_two_succ (fun j => combineHalves (fun i => x.val * w'.b i)
      (fun i => (x⁻¹ : Fˣ).val * w'.b i) j • gens.h j)]
  have hgL : (∑ i : Fin (2 ^ k), combineHalves (fun i => (x⁻¹ : Fˣ).val * w'.a i)
      (fun i => x.val * w'.a i) (leftIdx i) • gens.g (leftIdx i)) =
      ∑ i : Fin (2 ^ k), (w'.a i * (x⁻¹ : Fˣ).val) • leftHalf gens.g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change leftHalf (combineHalves _ _) i • leftHalf gens.g i = _
    rw [leftHalf_combineHalves, mul_comm]
  have hgR : (∑ i : Fin (2 ^ k), combineHalves (fun i => (x⁻¹ : Fˣ).val * w'.a i)
      (fun i => x.val * w'.a i) (rightIdx i) • gens.g (rightIdx i)) =
      ∑ i : Fin (2 ^ k), (w'.a i * x.val) • rightHalf gens.g i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change rightHalf (combineHalves _ _) i • rightHalf gens.g i = _
    rw [rightHalf_combineHalves, mul_comm]
  have hhL : (∑ i : Fin (2 ^ k), combineHalves (fun i => x.val * w'.b i)
      (fun i => (x⁻¹ : Fˣ).val * w'.b i) (leftIdx i) • gens.h (leftIdx i)) =
      ∑ i : Fin (2 ^ k), (w'.b i * x.val) • leftHalf gens.h i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change leftHalf (combineHalves _ _) i • leftHalf gens.h i = _
    rw [leftHalf_combineHalves, mul_comm]
  have hhR : (∑ i : Fin (2 ^ k), combineHalves (fun i => x.val * w'.b i)
      (fun i => (x⁻¹ : Fˣ).val * w'.b i) (rightIdx i) • gens.h (rightIdx i)) =
      ∑ i : Fin (2 ^ k), (w'.b i * (x⁻¹ : Fˣ).val) • rightHalf gens.h i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change rightHalf (combineHalves _ _) i • rightHalf gens.h i = _
    rw [rightHalf_combineHalves, mul_comm]
  rw [hgL, hgR, hhL, hhR]

/-- Row-`j` entry of the `3 × 3` Vandermonde matrix `[1, y j, y j ^ 2]`. -/
@[expose] def ipaVandermonde3 {F : Type*} [Field F] (y : Fin 3 → F) (j k : Fin 3) : F :=
  match k with
  | 0 => 1
  | 1 => y j
  | 2 => y j ^ 2

/-- Denominator `∏_{m ≠ j} (y j - y m)` for 3-point Lagrange interpolation. -/
@[expose] def lagrangeDenom {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 0 - y 1) * (y 0 - y 2)
  | 1 => (y 1 - y 0) * (y 1 - y 2)
  | 2 => (y 2 - y 0) * (y 2 - y 1)

/-- Lagrange interpolation weights recovering the constant term (`R`) from `[1, y, y^2]`. -/
@[expose] def ipaLagrangeR {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 1 * y 2) / lagrangeDenom y 0
  | 1 => (y 0 * y 2) / lagrangeDenom y 1
  | 2 => (y 0 * y 1) / lagrangeDenom y 2

/-- Lagrange interpolation weights recovering the linear term (`P`) from `[1, y, y^2]`. -/
@[expose] def ipaLagrangeP {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => -(y 1 + y 2) / lagrangeDenom y 0
  | 1 => -(y 0 + y 2) / lagrangeDenom y 1
  | 2 => -(y 0 + y 1) / lagrangeDenom y 2

/-- Lagrange interpolation weights recovering the quadratic term (`L`) from `[1, y, y^2]`. -/
@[expose] def ipaLagrangeL {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => 1 / lagrangeDenom y 0
  | 1 => 1 / lagrangeDenom y 1
  | 2 => 1 / lagrangeDenom y 2

/-- Explicit `3 × 3` inverse of `ipaVandermonde3 y` (rows correspond to `R, P, L`). -/
@[expose] def ipaVandermonde3Inv {F : Type*} [Field F] (y : Fin 3 → F) (k j : Fin 3) : F :=
  match k with
  | 0 => ipaLagrangeR y j
  | 1 => ipaLagrangeP y j
  | 2 => ipaLagrangeL y j

/-- Exact `3 × 3` Vandermonde inverse identity `ipaVandermonde3Inv y * ipaVandermonde3 y = I`. -/
theorem ipaVandermonde3Inv_mul {F : Type*} [Field F] {y : Fin 3 → F}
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

/-- Weighted sum of folded witness decompositions under interpolation weights `c`. -/
@[expose] def weightedDecomp {F : Type*} [Field F] {k : ℕ}
    (c : Fin 3 → F) (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ (k + 1)) where
  a i := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (foldDecomp (x j) (w' j)).a i
  b i := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (foldDecomp (x j) (w' j)).b i
  z := ∑ j : Fin 3, (c j * (x j).val ^ 2) * (foldDecomp (x j) (w' j)).z

/-- Extract explicit generator-basis decompositions `(L, P, R)` from three nonzero challenges
`x : Fin 3 → Fˣ` and folded witnesses `w' : Fin 3 → IPAWitness F (2 ^ k)` by inverting the
`3 × 3` Vandermonde system `[1, x_j ^ 2, x_j ^ 4]`. -/
@[expose] def ipaExtract3 {F : Type*} [Field F] {k : ℕ}
    (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) :
    IPATripleDecomp F (2 ^ (k + 1)) :=
  let y : Fin 3 → F := fun j => (x j).val ^ 2
  { L := weightedDecomp (ipaLagrangeL y) x w'
    P := weightedDecomp (ipaLagrangeP y) x w'
    R := weightedDecomp (ipaLagrangeR y) x w' }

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
    basisSMul (c j * (x j).val ^ 2) (foldDecomp (x j) (w' j))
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
      smul_smul]
    have hx : (x j).val ^ 2 * ((x j)⁻¹ : Fˣ).val ^ 2 = 1 := by
      have h1 : (x j).val * ((x j)⁻¹ : Fˣ).val = 1 := Units.mul_inv (x j)
      calc (x j).val ^ 2 * ((x j)⁻¹ : Fˣ).val ^ 2
          = ((x j).val * ((x j)⁻¹ : Fˣ).val) ^ 2 := by ring
        _ = 1 := by rw [h1, one_pow]
    rw [show (c j * (x j).val ^ 2) * ((x j)⁻¹ : Fˣ).val ^ 2 = c j * 1 by
      calc (c j * (x j).val ^ 2) * ((x j)⁻¹ : Fˣ).val ^ 2
          = c j * ((x j).val ^ 2 * ((x j)⁻¹ : Fˣ).val ^ 2) := by ring
        _ = c j * 1 := by rw [hx]]
    rw [show (c j * (x j).val ^ 2) * (x j).val ^ 2 = c j * ((x j).val ^ 2) ^ 2 by ring]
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
  have hR0 := ipaVandermonde3Inv_mul hx 0 0
  have hR1 := ipaVandermonde3Inv_mul hx 0 1
  have hR2 := ipaVandermonde3Inv_mul hx 0 2
  have hP0 := ipaVandermonde3Inv_mul hx 1 0
  have hP1 := ipaVandermonde3Inv_mul hx 1 1
  have hP2 := ipaVandermonde3Inv_mul hx 1 2
  have hL0 := ipaVandermonde3Inv_mul hx 2 0
  have hL1 := ipaVandermonde3Inv_mul hx 2 1
  have hL2 := ipaVandermonde3Inv_mul hx 2 2
  simp only [ipaVandermonde3Inv, ipaVandermonde3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    at hR0 hR1 hR2 hP0 hP1 hP2 hL0 hL1 hL2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ipaExtract3]
    rw [ipaBasisCommit_weightedDecomp gens P round x w' hw (ipaLagrangeL y)]
    rw [hL0, hL1, hL2, zero_smul, zero_smul, one_smul, zero_add, zero_add]
  · dsimp only [ipaExtract3]
    rw [ipaBasisCommit_weightedDecomp gens P round x w' hw (ipaLagrangeP y)]
    rw [hP0, hP1, hP2, zero_smul, zero_smul, one_smul, zero_add, add_zero]
  · dsimp only [ipaExtract3]
    rw [ipaBasisCommit_weightedDecomp gens P round x w' hw (ipaLagrangeR y)]
    rw [hR0, hR1, hR2, zero_smul, zero_smul, one_smul, add_zero, add_zero]

private theorem cubic_eq_zero_of_four_roots {F : Type*} [Field F]
    {c₃ c₂ c₁ c₀ : F} {y : Fin 4 → F} (hy : Pairwise (fun i j => y i ≠ y j))
    (hroots : ∀ j : Fin 4, c₃ * y j ^ 3 + c₂ * y j ^ 2 + c₁ * y j + c₀ = 0) :
    c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have hdiff1 (j : Fin 4) (hj : j ≠ 0) :
      c₃ * (y j ^ 2 + y j * y 0 + y 0 ^ 2) + c₂ * (y j + y 0) + c₁ = 0 := by
    have hsub : (y j - y 0) * (c₃ * (y j ^ 2 + y j * y 0 + y 0 ^ 2) + c₂ * (y j + y 0) + c₁) =
        0 := by
      calc (y j - y 0) * (c₃ * (y j ^ 2 + y j * y 0 + y 0 ^ 2) + c₂ * (y j + y 0) + c₁)
          = (c₃ * y j ^ 3 + c₂ * y j ^ 2 + c₁ * y j + c₀) -
              (c₃ * y 0 ^ 3 + c₂ * y 0 ^ 2 + c₁ * y 0 + c₀) := by ring
        _ = 0 - 0 := by rw [hroots j, hroots 0]
        _ = 0 := sub_zero 0
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hy hj))
  have d1 := hdiff1 1 (by decide)
  have d2 := hdiff1 2 (by decide)
  have d3 := hdiff1 3 (by decide)
  have hdiff2 (j : Fin 4) (hj1 : j ≠ 1) (hdj :
      c₃ * (y j ^ 2 + y j * y 0 + y 0 ^ 2) + c₂ * (y j + y 0) + c₁ = 0) :
      c₃ * (y j + y 1 + y 0) + c₂ = 0 := by
    have hsub : (y j - y 1) * (c₃ * (y j + y 1 + y 0) + c₂) = 0 := by
      calc (y j - y 1) * (c₃ * (y j + y 1 + y 0) + c₂)
          = (c₃ * (y j ^ 2 + y j * y 0 + y 0 ^ 2) + c₂ * (y j + y 0) + c₁) -
              (c₃ * (y 1 ^ 2 + y 1 * y 0 + y 0 ^ 2) + c₂ * (y 1 + y 0) + c₁) := by ring
        _ = 0 - 0 := by rw [hdj, d1]
        _ = 0 := sub_zero 0
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hy hj1))
  have e2 := hdiff2 2 (by decide) d2
  have e3 := hdiff2 3 (by decide) d3
  have hc3 : c₃ = 0 := by
    have hsub : (y 3 - y 2) * c₃ = 0 := by
      calc (y 3 - y 2) * c₃
          = (c₃ * (y 3 + y 1 + y 0) + c₂) - (c₃ * (y 2 + y 1 + y 0) + c₂) := by ring
        _ = 0 - 0 := by rw [e3, e2]
        _ = 0 := sub_zero 0
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hy (by decide)))
  have hc2 : c₂ = 0 := by
    rw [hc3, zero_mul, zero_add] at e2
    exact e2
  have hc1 : c₁ = 0 := by
    rw [hc3, hc2, zero_mul, zero_mul, zero_add, zero_add] at d1
    exact d1
  have hc0 : c₀ = 0 := by
    have h0 := hroots 0
    rw [hc3, hc2, hc1, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add] at h0
    exact h0
  exact ⟨hc3, hc2, hc1, hc0⟩

private theorem quadratic_inv_unique_at_center {F : Type*} [Field F]
    {a b c : F} {y : Fin 3 → F} (hy : Pairwise (fun i j => y i ≠ y j))
    (h : ∀ j : Fin 3, y j ^ 2 * a + y j * b + c = 0) :
    b = 0 := by
  have hcP0 := ipaVandermonde3Inv_mul hy 1 0
  have hcP1 := ipaVandermonde3Inv_mul hy 1 1
  have hcP2 := ipaVandermonde3Inv_mul hy 1 2
  simp only [ipaVandermonde3Inv, ipaVandermonde3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    at hcP0 hcP1 hcP2
  have hsum : ∑ j : Fin 3, ipaLagrangeP y j * (y j ^ 2 * a + y j * b + c) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h j, mul_zero]
  have hexpand : ∑ j : Fin 3, ipaLagrangeP y j * (y j ^ 2 * a + y j * b + c) =
      (∑ j : Fin 3, ipaLagrangeP y j * y j ^ 2) * a +
        (∑ j : Fin 3, ipaLagrangeP y j * y j) * b +
        (∑ j : Fin 3, ipaLagrangeP y j * 1) * c := by
    simp only [Finset.sum_mul]
    simp_rw [mul_add, ← mul_assoc]
    simp only [Finset.sum_add_distrib, mul_one]
  rw [hexpand, hcP0, hcP1, hcP2, zero_mul, one_mul, zero_mul, zero_add, add_zero] at hsum
  exact hsum

/-- Output of single-step extraction: either a valid witness `(a, b)` for `P` or a non-trivial
discrete-log relation among `gens`. -/
inductive IPAExtractResult {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (P : G) where
  | witness (w : IPAWitness F n) (hP : ipaCommit gens w = P)
  | relation (rel : DLRelation gens)

/-- Generator-basis discrepancy between `x ^ 2 • L + P + x⁻¹ ^ 2 • R` and folded witness `w'`. -/
@[expose] def stepDiscrepancy {F : Type*} [Field F] {k : ℕ}
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fˣ) (w' : IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ (k + 1)) :=
  basisSub
    (basisAdd (basisSMul (x.val ^ 2) dec.L)
      (basisAdd dec.P (basisSMul ((x⁻¹ : Fˣ).val ^ 2) dec.R)))
    (foldDecomp x w')

/-- The step discrepancy evaluates to `0 : G` whenever `(dec.L, dec.P, dec.R)` represent
`(round.L, P, round.R)` and `w'` verifies for `x`. -/
theorem ipaBasisCommit_stepDiscrepancy {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (dec : IPATripleDecomp F (2 ^ (k + 1)))
    (hL : ipaBasisCommit gens dec.L = round.L)
    (hP : ipaBasisCommit gens dec.P = P)
    (hR : ipaBasisCommit gens dec.R = round.R)
    (x : Fˣ) (w' : IPAWitness F (2 ^ k))
    (hw : ipaCommit (ipaFoldGenerators gens x) w' = ipaFoldTarget P round x) :
    ipaBasisCommit gens (stepDiscrepancy dec x w') = 0 := by
  simp only [stepDiscrepancy, ipaBasisCommit_sub, ipaBasisCommit_add, ipaBasisCommit_smul,
    ipaBasisCommit_foldDecomp, hL, hP, hR, hw, ipaFoldTarget]
  abel

/-- When all four step discrepancies vanish identically, `dec.P.a` and `dec.P.b` form a valid
`IPAWitness` for `P` including the inner product `ipaInner dec.P.a dec.P.b = dec.P.z`. -/
theorem extract_witness_of_all_discrepancy_zero {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (hP : ipaBasisCommit gens dec.P = P)
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hzero : ∀ j : Fin 4, stepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩) :
    ipaCommit gens ⟨dec.P.a, dec.P.b⟩ = P := by
  have hxinv (j : Fin 4) : (x j).val * ((x j)⁻¹ : Fˣ).val = 1 := Units.mul_inv (x j)
  have ha_eq (i : Fin (2 ^ k)) (j : Fin 4) :
      (w' j).a i = (x j).val * leftHalf dec.P.a i + ((x j)⁻¹ : Fˣ).val * rightHalf dec.P.a i := by
    have haL (m : Fin 4) : (stepDiscrepancy dec (x m) (w' m)).a (leftIdx i) = 0 := by
      rw [hzero m]; rfl
    have haR (m : Fin 4) : (stepDiscrepancy dec (x m) (w' m)).a (rightIdx i) = 0 := by
      rw [hzero m]; rfl
    have hroots (m : Fin 4) :
        leftHalf dec.L.a i * ((x m).val ^ 2) ^ 3 +
          (leftHalf dec.P.a i - rightHalf dec.L.a i) * ((x m).val ^ 2) ^ 2 +
          (leftHalf dec.R.a i - rightHalf dec.P.a i) * ((x m).val ^ 2) +
          (-rightHalf dec.R.a i) = 0 := by
      have hmL := haL m
      have hmR := haR m
      simp only [stepDiscrepancy, basisSub, basisAdd, basisSMul, foldDecomp] at hmL hmR
      change (x m).val ^ 2 * leftHalf dec.L.a i +
          (leftHalf dec.P.a i + ((x m)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.R.a i) -
          leftHalf (combineHalves (fun i => ((x m)⁻¹ : Fˣ).val * (w' m).a i)
            (fun i => (x m).val * (w' m).a i)) i = 0 at hmL
      change (x m).val ^ 2 * rightHalf dec.L.a i +
          (rightHalf dec.P.a i + ((x m)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.R.a i) -
          rightHalf (combineHalves (fun i => ((x m)⁻¹ : Fˣ).val * (w' m).a i)
            (fun i => (x m).val * (w' m).a i)) i = 0 at hmR
      rw [leftHalf_combineHalves] at hmL
      rw [rightHalf_combineHalves] at hmR
      have hmL' : ((x m)⁻¹ : Fˣ).val * (w' m).a i =
          (x m).val ^ 2 * leftHalf dec.L.a i + leftHalf dec.P.a i +
            ((x m)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.R.a i := by
        rw [add_assoc]
        exact (sub_eq_zero.mp hmL).symm
      have hmR' : (x m).val * (w' m).a i =
          (x m).val ^ 2 * rightHalf dec.L.a i + rightHalf dec.P.a i +
            ((x m)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.R.a i := by
        rw [add_assoc]
        exact (sub_eq_zero.mp hmR).symm
      have hwdiff : (x m).val ^ 4 * (((x m)⁻¹ : Fˣ).val * (w' m).a i) -
          (x m).val ^ 2 * ((x m).val * (w' m).a i) = 0 := by
        have h1 : (x m).val * ((x m)⁻¹ : Fˣ).val = 1 := hxinv m
        calc (x m).val ^ 4 * (((x m)⁻¹ : Fˣ).val * (w' m).a i) -
              (x m).val ^ 2 * ((x m).val * (w' m).a i)
            = (x m).val ^ 3 * ((x m).val * ((x m)⁻¹ : Fˣ).val) * (w' m).a i -
                (x m).val ^ 3 * (w' m).a i := by ring
          _ = 0 := by rw [h1, mul_one, sub_self]
      rw [hmL', hmR'] at hwdiff
      have hsqinv : (x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2 = 1 := by
        calc (x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2
            = ((x m).val * ((x m)⁻¹ : Fˣ).val) ^ 2 := by ring
          _ = 1 := by rw [hxinv m, one_pow]
      have hpow4 : (x m).val ^ 4 * ((x m)⁻¹ : Fˣ).val ^ 2 = (x m).val ^ 2 := by
        calc (x m).val ^ 4 * ((x m)⁻¹ : Fˣ).val ^ 2
            = (x m).val ^ 2 * ((x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2) := by ring
          _ = (x m).val ^ 2 := by rw [hsqinv, mul_one]
      have hwdiff2 :
          (x m).val ^ 4 * ((x m).val ^ 2 * leftHalf dec.L.a i + leftHalf dec.P.a i) +
              (x m).val ^ 2 * leftHalf dec.R.a i -
            ((x m).val ^ 2 * ((x m).val ^ 2 * rightHalf dec.L.a i + rightHalf dec.P.a i) +
              rightHalf dec.R.a i) = 0 := by
        calc (x m).val ^ 4 * ((x m).val ^ 2 * leftHalf dec.L.a i + leftHalf dec.P.a i) +
                (x m).val ^ 2 * leftHalf dec.R.a i -
              ((x m).val ^ 2 * ((x m).val ^ 2 * rightHalf dec.L.a i + rightHalf dec.P.a i) +
                rightHalf dec.R.a i)
            = (x m).val ^ 4 * ((x m).val ^ 2 * leftHalf dec.L.a i + leftHalf dec.P.a i +
                  ((x m)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.R.a i) -
                (x m).val ^ 2 * ((x m).val ^ 2 * rightHalf dec.L.a i + rightHalf dec.P.a i +
                  ((x m)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.R.a i) +
                ((x m).val ^ 2 - (x m).val ^ 4 * ((x m)⁻¹ : Fˣ).val ^ 2) * leftHalf dec.R.a i +
                ((x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2 - 1) * rightHalf dec.R.a i := by ring
          _ = 0 := by rw [hwdiff, hpow4, hsqinv]; ring
      rw [← hwdiff2]
      ring
    obtain ⟨c3, _, c1, c0⟩ := cubic_eq_zero_of_four_roots hx hroots
    have hrR : rightHalf dec.R.a i = 0 := by
      have : -rightHalf dec.R.a i = 0 := c0
      exact neg_eq_zero.mp this
    have hlR : leftHalf dec.R.a i = rightHalf dec.P.a i := sub_eq_zero.mp c1
    have hjL := haL j
    simp only [stepDiscrepancy, basisSub, basisAdd, basisSMul, foldDecomp] at hjL
    change (x j).val ^ 2 * leftHalf dec.L.a i +
        (leftHalf dec.P.a i + ((x j)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.R.a i) -
        leftHalf (combineHalves (fun i => ((x j)⁻¹ : Fˣ).val * (w' j).a i)
          (fun i => (x j).val * (w' j).a i)) i = 0 at hjL
    rw [leftHalf_combineHalves, c3, mul_zero, zero_add, hlR] at hjL
    have hjL' : ((x j)⁻¹ : Fˣ).val * (w' j).a i =
        leftHalf dec.P.a i + ((x j)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.P.a i :=
      (sub_eq_zero.mp hjL).symm
    calc (w' j).a i
        = (x j).val * (((x j)⁻¹ : Fˣ).val * (w' j).a i) := by
          calc (w' j).a i = ((x j).val * ((x j)⁻¹ : Fˣ).val) * (w' j).a i := by
                rw [hxinv j, one_mul]
            _ = _ := by ring
      _ = (x j).val * (leftHalf dec.P.a i + ((x j)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.P.a i) := by
          rw [hjL']
      _ = (x j).val * leftHalf dec.P.a i +
            ((x j).val * ((x j)⁻¹ : Fˣ).val) * ((x j)⁻¹ : Fˣ).val * rightHalf dec.P.a i := by
          ring
      _ = (x j).val * leftHalf dec.P.a i + ((x j)⁻¹ : Fˣ).val * rightHalf dec.P.a i := by
          rw [hxinv j, one_mul]
  have hb_eq (i : Fin (2 ^ k)) (j : Fin 4) :
      (w' j).b i = ((x j)⁻¹ : Fˣ).val * leftHalf dec.P.b i + (x j).val * rightHalf dec.P.b i := by
    have hbL (m : Fin 4) : (stepDiscrepancy dec (x m) (w' m)).b (leftIdx i) = 0 := by
      rw [hzero m]; rfl
    have hbR (m : Fin 4) : (stepDiscrepancy dec (x m) (w' m)).b (rightIdx i) = 0 := by
      rw [hzero m]; rfl
    have hroots (m : Fin 4) :
        rightHalf dec.L.b i * ((x m).val ^ 2) ^ 3 +
          (rightHalf dec.P.b i - leftHalf dec.L.b i) * ((x m).val ^ 2) ^ 2 +
          (rightHalf dec.R.b i - leftHalf dec.P.b i) * ((x m).val ^ 2) +
          (-leftHalf dec.R.b i) = 0 := by
      have hmL := hbL m
      have hmR := hbR m
      simp only [stepDiscrepancy, basisSub, basisAdd, basisSMul, foldDecomp] at hmL hmR
      change (x m).val ^ 2 * leftHalf dec.L.b i +
          (leftHalf dec.P.b i + ((x m)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.R.b i) -
          leftHalf (combineHalves (fun i => (x m).val * (w' m).b i)
            (fun i => ((x m)⁻¹ : Fˣ).val * (w' m).b i)) i = 0 at hmL
      change (x m).val ^ 2 * rightHalf dec.L.b i +
          (rightHalf dec.P.b i + ((x m)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.R.b i) -
          rightHalf (combineHalves (fun i => (x m).val * (w' m).b i)
            (fun i => ((x m)⁻¹ : Fˣ).val * (w' m).b i)) i = 0 at hmR
      rw [leftHalf_combineHalves] at hmL
      rw [rightHalf_combineHalves] at hmR
      have hmL' : (x m).val * (w' m).b i =
          (x m).val ^ 2 * leftHalf dec.L.b i + leftHalf dec.P.b i +
            ((x m)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.R.b i := by
        rw [add_assoc]
        exact (sub_eq_zero.mp hmL).symm
      have hmR' : ((x m)⁻¹ : Fˣ).val * (w' m).b i =
          (x m).val ^ 2 * rightHalf dec.L.b i + rightHalf dec.P.b i +
            ((x m)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.R.b i := by
        rw [add_assoc]
        exact (sub_eq_zero.mp hmR).symm
      have hwdiff : (x m).val ^ 4 * (((x m)⁻¹ : Fˣ).val * (w' m).b i) -
          (x m).val ^ 2 * ((x m).val * (w' m).b i) = 0 := by
        have h1 : (x m).val * ((x m)⁻¹ : Fˣ).val = 1 := hxinv m
        calc (x m).val ^ 4 * (((x m)⁻¹ : Fˣ).val * (w' m).b i) -
              (x m).val ^ 2 * ((x m).val * (w' m).b i)
            = (x m).val ^ 3 * ((x m).val * ((x m)⁻¹ : Fˣ).val) * (w' m).b i -
                (x m).val ^ 3 * (w' m).b i := by ring
          _ = 0 := by rw [h1, mul_one, sub_self]
      rw [hmR', hmL'] at hwdiff
      have hsqinv : (x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2 = 1 := by
        calc (x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2
            = ((x m).val * ((x m)⁻¹ : Fˣ).val) ^ 2 := by ring
          _ = 1 := by rw [hxinv m, one_pow]
      have hpow4 : (x m).val ^ 4 * ((x m)⁻¹ : Fˣ).val ^ 2 = (x m).val ^ 2 := by
        calc (x m).val ^ 4 * ((x m)⁻¹ : Fˣ).val ^ 2
            = (x m).val ^ 2 * ((x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2) := by ring
          _ = (x m).val ^ 2 := by rw [hsqinv, mul_one]
      have hwdiff2 :
          (x m).val ^ 4 * ((x m).val ^ 2 * rightHalf dec.L.b i + rightHalf dec.P.b i) +
              (x m).val ^ 2 * rightHalf dec.R.b i -
            ((x m).val ^ 2 * ((x m).val ^ 2 * leftHalf dec.L.b i + leftHalf dec.P.b i) +
              leftHalf dec.R.b i) = 0 := by
        calc (x m).val ^ 4 * ((x m).val ^ 2 * rightHalf dec.L.b i + rightHalf dec.P.b i) +
                (x m).val ^ 2 * rightHalf dec.R.b i -
              ((x m).val ^ 2 * ((x m).val ^ 2 * leftHalf dec.L.b i + leftHalf dec.P.b i) +
                leftHalf dec.R.b i)
            = (x m).val ^ 4 * ((x m).val ^ 2 * rightHalf dec.L.b i + rightHalf dec.P.b i +
                  ((x m)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.R.b i) -
                (x m).val ^ 2 * ((x m).val ^ 2 * leftHalf dec.L.b i + leftHalf dec.P.b i +
                  ((x m)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.R.b i) +
                ((x m).val ^ 2 - (x m).val ^ 4 * ((x m)⁻¹ : Fˣ).val ^ 2) * rightHalf dec.R.b i +
                ((x m).val ^ 2 * ((x m)⁻¹ : Fˣ).val ^ 2 - 1) * leftHalf dec.R.b i := by ring
          _ = 0 := by rw [hwdiff, hpow4, hsqinv]; ring
      rw [← hwdiff2]
      ring
    obtain ⟨c3, _, c1, c0⟩ := cubic_eq_zero_of_four_roots hx hroots
    have hlR : leftHalf dec.R.b i = 0 := neg_eq_zero.mp c0
    have hrR : rightHalf dec.R.b i = leftHalf dec.P.b i := sub_eq_zero.mp c1
    have hjR := hbR j
    simp only [stepDiscrepancy, basisSub, basisAdd, basisSMul, foldDecomp] at hjR
    change (x j).val ^ 2 * rightHalf dec.L.b i +
        (rightHalf dec.P.b i + ((x j)⁻¹ : Fˣ).val ^ 2 * rightHalf dec.R.b i) -
        rightHalf (combineHalves (fun i => (x j).val * (w' j).b i)
          (fun i => ((x j)⁻¹ : Fˣ).val * (w' j).b i)) i = 0 at hjR
    rw [rightHalf_combineHalves, c3, mul_zero, zero_add, hrR] at hjR
    have hjR' : ((x j)⁻¹ : Fˣ).val * (w' j).b i =
        rightHalf dec.P.b i + ((x j)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.P.b i :=
      (sub_eq_zero.mp hjR).symm
    calc (w' j).b i
        = (x j).val * (((x j)⁻¹ : Fˣ).val * (w' j).b i) := by
          calc (w' j).b i = ((x j).val * ((x j)⁻¹ : Fˣ).val) * (w' j).b i := by
                rw [hxinv j, one_mul]
            _ = _ := by ring
      _ = (x j).val * (rightHalf dec.P.b i + ((x j)⁻¹ : Fˣ).val ^ 2 * leftHalf dec.P.b i) := by
          rw [hjR']
      _ = ((x j).val * ((x j)⁻¹ : Fˣ).val) * ((x j)⁻¹ : Fˣ).val * leftHalf dec.P.b i +
            (x j).val * rightHalf dec.P.b i := by ring
      _ = ((x j)⁻¹ : Fˣ).val * leftHalf dec.P.b i + (x j).val * rightHalf dec.P.b i := by
          rw [hxinv j, one_mul]
  have hw_eq (j : Fin 4) : w' j = ipaFoldWitness ⟨dec.P.a, dec.P.b⟩ (x j) := by
    ext i
    · exact ha_eq i j
    · exact hb_eq i j
  have hz_eq (j : Fin 3) :
      ((x j.castSucc).val ^ 2) ^ 2 * (dec.L.z - ipaInner (leftHalf dec.P.a) (rightHalf dec.P.b)) +
        (x j.castSucc).val ^ 2 * (dec.P.z - ipaInner dec.P.a dec.P.b) +
        (dec.R.z - ipaInner (rightHalf dec.P.a) (leftHalf dec.P.b)) = 0 := by
    have hz := congrArg IPABasisDecomp.z (hzero j.castSucc)
    simp only [stepDiscrepancy, basisSub, basisAdd, basisSMul, foldDecomp] at hz
    rw [hw_eq j.castSucc, ipaInner_fold ⟨dec.P.a, dec.P.b⟩ (x j.castSucc)] at hz
    have hsqinv : (x j.castSucc).val ^ 2 * ((x j.castSucc)⁻¹ : Fˣ).val ^ 2 = 1 := by
      calc (x j.castSucc).val ^ 2 * ((x j.castSucc)⁻¹ : Fˣ).val ^ 2
          = ((x j.castSucc).val * ((x j.castSucc)⁻¹ : Fˣ).val) ^ 2 := by ring
        _ = 1 := by rw [hxinv j.castSucc, one_pow]
    calc ((x j.castSucc).val ^ 2) ^ 2 *
            (dec.L.z - ipaInner (leftHalf dec.P.a) (rightHalf dec.P.b)) +
          (x j.castSucc).val ^ 2 * (dec.P.z - ipaInner dec.P.a dec.P.b) +
          (dec.R.z - ipaInner (rightHalf dec.P.a) (leftHalf dec.P.b))
        = (x j.castSucc).val ^ 2 * ((x j.castSucc).val ^ 2 * dec.L.z +
            (dec.P.z + ((x j.castSucc)⁻¹ : Fˣ).val ^ 2 * dec.R.z) -
            ((x j.castSucc).val ^ 2 * ipaInner (leftHalf dec.P.a) (rightHalf dec.P.b) +
              ipaInner dec.P.a dec.P.b +
              ((x j.castSucc)⁻¹ : Fˣ).val ^ 2 *
                ipaInner (rightHalf dec.P.a) (leftHalf dec.P.b))) +
            (1 - (x j.castSucc).val ^ 2 * ((x j.castSucc)⁻¹ : Fˣ).val ^ 2) *
              (dec.R.z - ipaInner (rightHalf dec.P.a) (leftHalf dec.P.b)) := by ring
      _ = (x j.castSucc).val ^ 2 * 0 + (1 - 1) * _ := by rw [hz, hsqinv]
      _ = 0 := by ring
  have hy3 : Pairwise (fun i j : Fin 3 => (x i.castSucc).val ^ 2 ≠ (x j.castSucc).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  have hPz : dec.P.z = ipaInner dec.P.a dec.P.b :=
    sub_eq_zero.mp (quadratic_inv_unique_at_center hy3 hz_eq)
  calc ipaCommit gens ⟨dec.P.a, dec.P.b⟩
      = ipaBasisCommit gens dec.P := by
        simp only [ipaCommit, ipaBasisCommit, hPz]
    _ = P := hP

/-- Find the first challenge index `j : Fin 4` whose step discrepancy has a nonzero coordinate. -/
@[expose] def findNonzeroDiscrepancy {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    Option (Fin 4) :=
  (List.finRange 4).find? fun j =>
    decide ((stepDiscrepancy dec (x j) (w' j)).a ≠ 0 ∨
      (stepDiscrepancy dec (x j) (w' j)).b ≠ 0 ∨
      (stepDiscrepancy dec (x j) (w' j)).z ≠ 0)

/-- Single-step algebraic Bulletproofs extractor: given commitment `P`, round message `round`,
four nonzero challenges `x : Fin 4 → Fˣ` with pairwise distinct squares `x_i ^ 2 ≠ x_j ^ 2`, and
valid folded openings `w' : Fin 4 → IPAWitness F (2 ^ k)`, returns either a valid opening
`w : IPAWitness F (2 ^ (k + 1))` of `P` (including exact inner product) or an explicit nontrivial
discrete-log relation among `gens`. -/
@[expose] def ipaExtractStep {F G : Type*} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    IPAExtractResult gens P :=
  let x3 : Fin 3 → Fˣ := fun j => x j.castSucc
  let dec := ipaExtract3 x3 (fun j => w' j.castSucc)
  let h3 :=
    have hx3 : Pairwise (fun i j : Fin 3 => (x3 i).val ^ 2 ≠ (x3 j).val ^ 2) :=
      fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
    ipaExtract3_spec gens P round x3 hx3 (fun j => w' j.castSucc) (fun j => hw j.castSucc)
  match hfind : findNonzeroDiscrepancy dec x w' with
  | some j =>
    let δ := stepDiscrepancy dec (x j) (w' j)
    have hsat : δ.a ≠ 0 ∨ δ.b ≠ 0 ∨ δ.z ≠ 0 := by
      have hspec := List.find?_some hfind
      simpa only [δ, decide_eq_true_eq] using hspec
    have hnontriv : (∃ i, δ.a i ≠ 0) ∨ (∃ i, δ.b i ≠ 0) ∨ δ.z ≠ 0 := by
      rcases hsat with ha | hb | hz
      · exact Or.inl (Function.ne_iff.mp ha)
      · exact Or.inr (Or.inl (Function.ne_iff.mp hb))
      · exact Or.inr (Or.inr hz)
    have hzero : ipaBasisCommit gens δ = 0 := by
      obtain ⟨hL, hP, hR⟩ := h3
      exact ipaBasisCommit_stepDiscrepancy gens P round dec hL hP hR (x j) (w' j) (hw j)
    IPAExtractResult.relation ⟨δ, hnontriv, hzero⟩
  | none =>
    have hnone : ∀ j : Fin 4, stepDiscrepancy dec (x j) (w' j) = ⟨0, 0, 0⟩ := by
      intro j
      have hfalse := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simp only [decide_eq_true_eq, not_or, not_not] at hfalse
      obtain ⟨ha, hb, hz⟩ := hfalse
      exact IPABasisDecomp.ext ha hb hz
    have hP : ipaBasisCommit gens dec.P = P := by
      obtain ⟨_, hP, _⟩ := h3
      exact hP
    IPAExtractResult.witness ⟨dec.P.a, dec.P.b⟩
      (extract_witness_of_all_discrepancy_zero gens P dec hP x hx w' hnone)

end Extraction

end Cslib.Crypto.Protocols.BulletproofIPA
