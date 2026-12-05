/-
Copyright (c) 2026 Samuel Schlesinger, real-roots. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, real-roots
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import Mathlib.Algebra.Field.ZMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg.Inv
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Normal-form LWE reductions and polynomial-time Gaussian inversion

Decision and search LWE in normal form — where the secret is drawn from the error distribution —
relate to their standard uniform-secret variants via Peikert's leading-block transformation,
losing at most the probability that a uniform `n × n` matrix over `ZMod q` is singular.

Given `n + m` samples `[A * s + e | A]`, the sample transformation splits `A` into a top `n × n`
block `A₁` and a bottom block `A₂`. When `A₁` is invertible it outputs the `m` samples
`[A' * e₁ + e₂ | A']` with `A' = -A₂ A₁⁻¹`, whose secret is the top error vector `e₁`; the
uniform secret `s` cancels. Otherwise it gives up. The loss is the probability that a uniform
`n × n` matrix is singular.

Here `gaussInv?` computes matrix inversion via two-pass Gaussian elimination over `ZMod q`
(`Cslib.Complexity.ZModLinAlg.invertMatrix?`), and `reduceNormalDecision` and `reduceNormalSearch`
are realized by polynomial-time word pipelines, yielding uniform `IsPPTOn` / `IsPPT` reduction
witnesses (#3673) and asymptotic reductions when the singularity probability is negligible.

## Main definitions

* `Cslib.Crypto.PrimeLWE.gaussInv?`: Gaussian elimination inversion over prime `ZMod q`.
* `Cslib.Crypto.PrimeLWE.reduceNormalDecision`: Finite sample-transformation caller for Decision
  LWE.
* `Cslib.Crypto.PrimeLWE.reduceNormalSearch`: Finite sample-transformation and secret-recovery
  caller for Search LWE.

## Main results

* `Cslib.Crypto.PrimeLWE.decisionNormalForm`: finite step bounding the error-secret decision-LWE
  advantage by `reduceNormalDecision`'s uniform-secret advantage plus the singularity probability.
* `Cslib.Crypto.PrimeLWE.searchNormalForm`: the corresponding finite step for search LWE.
* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceNormalDecision`,
  `Cslib.Crypto.PrimeLWE.isPPT_reduceNormalDecision`: uniform PPT witnesses for Decision LWE.
* `Cslib.Crypto.PrimeLWE.isPPTOn_reduceNormalSearch`,
  `Cslib.Crypto.PrimeLWE.isPPT_reduceNormalSearch`: uniform PPT witnesses for Search LWE.
* `Cslib.Crypto.PrimeLWE.decisionNormalForm_indistinguishable`,
  `Cslib.Crypto.PrimeLWE.searchNormalForm_negligible`: asymptotic normal-form reductions.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
  (May 2, 2009 author PDF).
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016] (February 17, 2016 author PDF),
  Section 4.2.1, unnumbered "Normal form" paragraph (printed p. 23), for the error-secret sample
  transformation from `n + m` uniform-secret samples to `m` error-secret samples and its
  singular-block loss.
-/

public section

namespace Cslib.Crypto.PrimeLWE
open LWE

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix

/-- Decode a vector over ZMod q. -/
def decodeZModVec (n q : ℕ) (word : List Bool) : Fin n → ZMod q :=
  let lst := (frames word).map (fun w => (decodeIntBin w : ZMod q))
  fun i => lst.getD i.val 0

/-- Decode a matrix over ZMod q. -/
def decodeMatrix (n m q : ℕ) (word : List Bool) : Matrix (Fin n) (Fin m) (ZMod q) :=
  let lstlst := (frames word).map (fun r => (frames r).map (fun w => (decodeIntBin w : ZMod q)))
  fun i j => (lstlst.getD i.val []).getD j.val 0

/-- The inverse of a square matrix over `ZMod q`, or `none` when it is singular, computed via
two-pass Gaussian elimination (`Cslib.Complexity.ZModLinAlg.invertMatrix?`). -/
@[nolint unusedArguments]
def gaussInv? {n q : ℕ} [Fact (Nat.Prime q)] (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    Option (Matrix (Fin n) (Fin n) (ZMod q)) :=
  (Cslib.Complexity.ZModLinAlg.invertMatrix? q n
      (Cslib.Complexity.ZModLinAlg.matrixToRows A)).map
    (Cslib.Complexity.ZModLinAlg.rowsToMatrix n q)

theorem gaussInv?_eq_some_inv {n q : ℕ} [Fact (Nat.Prime q)]
    (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    A.det ≠ 0 ↔ gaussInv? A = some A⁻¹ := by
  have hspec := Cslib.Complexity.ZModLinAlg.invertMatrix?_matrixToRows_eq_some_inv
    (Fact.out : Nat.Prime q) A
  constructor
  · intro hdet
    obtain ⟨inv, hinv, hmat⟩ := hspec.mp hdet
    simp [gaussInv?, hinv, hmat]
  · intro hgauss
    dsimp only [gaussInv?] at hgauss
    cases hinv : Cslib.Complexity.ZModLinAlg.invertMatrix? q n
        (Cslib.Complexity.ZModLinAlg.matrixToRows A) with
    | none => simp [hinv] at hgauss
    | some inv =>
      have hne := (Cslib.Complexity.ZModLinAlg.invertMatrix?_spec
        (Fact.out : Nat.Prime q) hinv).1
      simpa [Cslib.Complexity.ZModLinAlg.rowsToMatrix_matrixToRows] using hne

/-- Extract the top block. -/
def topBlock {m n q : ℕ}
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q) :=
  fun i j => A (Fin.castAdd m i) j

/-- Extract the bottom block. -/
def bottomBlock {m n q : ℕ}
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) : Matrix (Fin m) (Fin n) (ZMod q) :=
  fun i j => A (Fin.natAdd n i) j

/-- Extract the top `n` elements. -/
def topVec {m n q : ℕ} (b : Fin (n + m) → ZMod q) : Fin n → ZMod q :=
  fun i => b (Fin.castAdd m i)

/-- Extract the bottom `m` elements. -/
def bottomVec {m n q : ℕ} (b : Fin (n + m) → ZMod q) : Fin m → ZMod q :=
  fun i => b (Fin.natAdd n i)

/-- Transform a sample into an error-secret sample using a computed inverse `inv` of the top
block. -/
def transform {m n q : ℕ}
    (inv : Matrix (Fin n) (Fin n) (ZMod q))
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q))
    (b : Fin (n + m) → ZMod q) :
    Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) :=
  let A2 := bottomBlock A
  let b1 := topVec b
  let b2 := bottomVec b
  let A' := -(A2 * inv)
  let b' := b2 + A' *ᵥ b1
  (A', b')

/-- Transform an augmented matrix using a computed inverse `inv` of its top block. -/
def transformAugmented {m n q : ℕ}
    (inv : Matrix (Fin n) (Fin n) (ZMod q))
    (Ab : Matrix (Fin (n + m)) (Fin (n + 1)) (ZMod q)) :
    Matrix (Fin m) (Fin (n + 1)) (ZMod q) :=
  let A := fun i j => Ab i (Fin.succ j)
  let b := fun (i : Fin (n + m)) => Ab i (0 : Fin (n + 1))
  let (A', b') := transform inv A b
  fun i => Fin.cons (b' i) (A' i)

/-- Finite sample-transformation caller for Decision LWE in normal form. -/
def reduceNormalDecision {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp Bool)
    (word : List Bool) : ProbComp Bool := do
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let A := fun i j => Ab i (Fin.succ j)
  let A1 := topBlock A
  match gaussInv? A1 with
  | none =>
    pure false
  | some inv =>
    let Ab' := transformAugmented inv Ab
    let word' := encMatrix m (n + 1) q Ab'
    adversary word'

/-- Finite sample-transformation caller for Search LWE in normal form. -/
def reduceNormalSearch {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp (List Bool))
    (word : List Bool) : ProbComp (List Bool) := do
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let A := fun i j => Ab i (Fin.succ j)
  let b := fun (i : Fin (n + m)) => Ab i (0 : Fin (n + 1))
  let A1 := topBlock A
  match gaussInv? A1 with
  | none =>
    pure []
  | some inv =>
    let Ab' := transformAugmented inv Ab
    let word' := encMatrix m (n + 1) q Ab'
    let guessWord ← adversary word'
    let e1 := decodeZModVec n q guessWord
    let b1 := topVec b
    let s := inv *ᵥ (b1 - e1)
    pure (encZModVec n q s)

/-! ### Correctness of the reductions -/

section Proofs

variable {n m q : ℕ} [Fact (Nat.Prime q)]

/-- Characterize `gaussInv?` on both singular and invertible matrices over prime `ZMod q`. -/
theorem gaussInv?_eq (A : Matrix (Fin n) (Fin n) (ZMod q)) :
    gaussInv? A = if A.det = 0 then none else some A⁻¹ := by
  by_cases h : A.det = 0
  · simp only [h, ↓reduceIte, gaussInv?, Option.map_eq_none_iff]
    cases hinv : Cslib.Complexity.ZModLinAlg.invertMatrix? q n
        (Cslib.Complexity.ZModLinAlg.matrixToRows A) with
    | none => rfl
    | some inv =>
      have hne := (Cslib.Complexity.ZModLinAlg.invertMatrix?_spec
        (Fact.out : Nat.Prime q) hinv).1
      rw [Cslib.Complexity.ZModLinAlg.rowsToMatrix_matrixToRows] at hne
      exact absurd h hne
  · simpa [h] using (gaussInv?_eq_some_inv A).mp h

omit [Fact (Nat.Prime q)] in
private theorem decodeZModVec_encZModVec (v : Fin n → ZMod q) :
    decodeZModVec n q (encZModVec n q v) = v := by
  funext i
  simp only [decodeZModVec, encZModVec, encZMod, Function.Embedding.coeFn_mk, frames_encList,
    List.map_map, Function.comp_def, decodeIntBin_encIntBin, ZMod.intCast_zmod_cast]
  simp

omit [Fact (Nat.Prime q)] in
/-- Decoding inverts the matrix encoding. -/
theorem decodeMatrix_encMatrix (M : Matrix (Fin n) (Fin m) (ZMod q)) :
    decodeMatrix n m q (encMatrix n m q M) = M := by
  funext i j
  simp only [decodeMatrix, encMatrix, encZMod, Function.Embedding.coeFn_mk, frames_encList,
    List.map_map, Function.comp_def, decodeIntBin_encIntBin, ZMod.intCast_zmod_cast]
  simp

private theorem map_neg_mul_inv (A1 : Matrix (Fin n) (Fin n) (ZMod q)) (hA1 : A1.det ≠ 0) :
    PMF.map (fun A2 : Matrix (Fin m) (Fin n) (ZMod q) => -(A2 * A1⁻¹))
      (PMF.uniformOfFintype _) = PMF.uniformOfFintype _ := by
  have hu := isUnit_iff_ne_zero.mpr hA1
  exact PMF.uniformOfFintype_map_equiv
    ({ toFun := fun A2 => -(A2 * A1⁻¹)
       invFun := fun A2' => -(A2' * A1)
       left_inv := fun A2 => by simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]
       right_inv := fun A2' => by simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu] } :
      Matrix (Fin m) (Fin n) (ZMod q) ≃ Matrix (Fin m) (Fin n) (ZMod q))

omit [Fact (Nat.Prime q)] in
private theorem publicMatrix_tail {k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin k → ZMod q) :
    (fun i j => publicMatrix A s e i (Fin.succ j)) = A := by
  funext i j
  simp [publicMatrix]

private theorem publicMatrix_head {k : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin k → ZMod q) :
    (fun i => publicMatrix A s e i 0) = A *ᵥ s + e := by
  funext i
  simp [publicMatrix]

private theorem transformAugmented_publicMatrix (A : Matrix (Fin (n + m)) (Fin n) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (n + m) → ZMod q) (h : (topBlock A).det ≠ 0) :
    transformAugmented (topBlock A)⁻¹ (publicMatrix A s e) =
      publicMatrix (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e) := by
  have hu : IsUnit (topBlock A).det := isUnit_iff_ne_zero.mpr h
  have key : bottomVec (A *ᵥ s + e) + (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ topVec (A *ᵥ s + e) =
      (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ topVec e + bottomVec e := by
    change bottomBlock A *ᵥ s + bottomVec e +
        (-(bottomBlock A * (topBlock A)⁻¹)) *ᵥ (topBlock A *ᵥ s + topVec e) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.neg_mulVec]
    abel
  simp only [transformAugmented, transform, publicMatrix_tail, publicMatrix_head, key]
  rfl

private theorem eval_reduceNormalDecision_publicMatrix (adversary : List Bool → ProbComp Bool)
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin (n + m) → ZMod q) :
    ProbComp.eval (reduceNormalDecision (n := n) (m := m) (q := q) adversary
        (encMatrix _ _ _ (publicMatrix A s e))) =
      if (topBlock A).det = 0 then PMF.pure false else
        ProbComp.eval (adversary (encMatrix _ _ _
          (publicMatrix (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e)))) := by
  unfold reduceNormalDecision
  rw [decodeMatrix_encMatrix]
  simp only [publicMatrix_tail, gaussInv?_eq]
  if h : (topBlock A).det = 0 then simp [h]
  else simp only [h, ↓reduceIte, transformAugmented_publicMatrix A s e h]

private theorem eval_reduceNormalSearch_publicMatrix
    (adversary : List Bool → ProbComp (List Bool))
    (A : Matrix (Fin (n + m)) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin (n + m) → ZMod q)
    (h : (topBlock A).det ≠ 0) :
    ProbComp.eval (reduceNormalSearch (n := n) (m := m) (q := q) adversary
        (encMatrix _ _ _ (publicMatrix A s e))) =
      (ProbComp.eval (adversary (encMatrix _ _ _
        (publicMatrix (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e))))).bind
        fun g => PMF.pure (encZModVec n q ((topBlock A)⁻¹ *ᵥ
          (topBlock A *ᵥ s + topVec e - decodeZModVec n q g))) := by
  unfold reduceNormalSearch
  rw [decodeMatrix_encMatrix]
  simp only [publicMatrix_tail, publicMatrix_head, gaussInv?_eq, h, ↓reduceIte,
    transformAugmented_publicMatrix A s e h, pmf_norm]
  rfl

/-- Stack a top block on a bottom block. -/
private def stackRows (A1 : Matrix (Fin n) (Fin n) (ZMod q))
    (A2 : Matrix (Fin m) (Fin n) (ZMod q)) : Matrix (Fin (n + m)) (Fin n) (ZMod q) :=
  Fin.append A1 A2

omit [Fact (Nat.Prime q)] in
private theorem topBlock_stackRows (A1 : Matrix (Fin n) (Fin n) (ZMod q))
    (A2 : Matrix (Fin m) (Fin n) (ZMod q)) : topBlock (stackRows A1 A2) = A1 := by
  funext i j
  exact congrFun (Fin.append_left A1 A2 i) j

omit [Fact (Nat.Prime q)] in
private theorem bottomBlock_stackRows (A1 : Matrix (Fin n) (Fin n) (ZMod q))
    (A2 : Matrix (Fin m) (Fin n) (ZMod q)) : bottomBlock (stackRows A1 A2) = A2 := by
  funext i j
  exact congrFun (Fin.append_right A1 A2 i) j

omit [Fact (Nat.Prime q)] in
private theorem topVec_append (e1 : Fin n → ZMod q) (e2 : Fin m → ZMod q) :
    topVec (Fin.append e1 e2) = e1 :=
  funext (Fin.append_left e1 e2)

omit [Fact (Nat.Prime q)] in
private theorem bottomVec_append (e1 : Fin n → ZMod q) (e2 : Fin m → ZMod q) :
    bottomVec (Fin.append e1 e2) = e2 :=
  funext (Fin.append_right e1 e2)

private theorem uniformOfFintype_matrix_split :
    PMF.uniformOfFintype (Matrix (Fin (n + m)) (Fin n) (ZMod q)) =
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).map fun A2 => (A1, A2)).map
        fun p => stackRows p.1 p.2 := by
  rw [PMF.uniformOfFintype_prod]
  exact (PMF.uniformOfFintype_map_equiv (Fin.appendEquiv n m)).symm

omit [Fact (Nat.Prime q)] in
private theorem pi_fin_add {γ : Type*} [Finite γ] (p : PMF γ) :
    PMF.pi (fun _ : Fin (n + m) => p) =
      ((PMF.pi fun _ : Fin n => p).bind fun e1 =>
        (PMF.pi fun _ : Fin m => p).map fun e2 => (e1, e2)).map
        fun x => Fin.append x.1 x.2 := by
  ext outcome
  have heq : (fun x : (Fin n → γ) × (Fin m → γ) => Fin.append x.1 x.2) = Fin.appendEquiv n m := rfl
  rw [heq, PMF.map_equiv_apply, PMF.bind_map_prodMk_apply]
  simpa only [PMF.pi_apply, Fin.appendEquiv_symm_apply] using
    Fin.prod_univ_add fun i => p (outcome i)

/-- The common shape of both reductions: drawing a full sample and giving up on a singular top
block is drawing the top block first, then an error-secret sample when the block is invertible. -/
private theorem bind_split {β : Type*} (noise : PMF (ZMod q)) (μ : PMF β)
    (K : Matrix (Fin m) (Fin n) (ZMod q) → (Fin n → ZMod q) → (Fin m → ZMod q) → PMF Bool) :
    (μ.bind fun _ => (PMF.uniformOfFintype (Matrix (Fin (n + m)) (Fin n) (ZMod q))).bind fun A =>
      (PMF.pi fun _ : Fin (n + m) => noise).bind fun e =>
        if (topBlock A).det = 0 then PMF.pure false else
          K (-(bottomBlock A * (topBlock A)⁻¹)) (topVec e) (bottomVec e)) =
    (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
      if A1.det = 0 then PMF.pure false else
        (PMF.pi fun _ : Fin n => noise).bind fun e1 =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A' =>
            (PMF.pi fun _ : Fin m => noise).bind fun e2 => K A' e1 e2 := by
  rw [PMF.bind_const, uniformOfFintype_matrix_split (n := n) (m := m) (q := q),
    pi_fin_add (n := n) (m := m)]
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, topBlock_stackRows,
    bottomBlock_stackRows, topVec_append, bottomVec_append]
  congr 1
  funext A1
  split_ifs with h
  · simp only [PMF.bind_const]
  · conv_rhs =>
      rw [PMF.bind_comm (PMF.pi fun _ : Fin n => noise), ← map_neg_mul_inv (m := m) A1 h]
    rw [PMF.bind_map]; rfl

omit [Fact (Nat.Prime q)] in
private theorem toReal_bind_ite_apply_true {α : Type*} (μ : PMF α) (P : α → Prop)
    [DecidablePred P] (g : PMF Bool) :
    ((μ.bind fun a => if P a then PMF.pure false else g) true).toReal =
      (1 - (μ.toOuterMeasure {a | P a}).toReal) * (g true).toReal := by
  have hsplit : (μ.bind fun a => if P a then PMF.pure false else g) true =
      μ.toOuterMeasure {a | P a}ᶜ * g true := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by by_cases h : P a <;> simp [h]
  have hcompl : (μ.toOuterMeasure {a | P a}ᶜ).toReal = 1 - (μ.toOuterMeasure {a | P a}).toReal := by
    linarith [PMF.toOuterMeasure_toReal_add_compl μ {a | P a}]
  rw [hsplit, ENNReal.toReal_mul, hcompl]

/-- On real samples, the decision reduction runs the adversary on an error-secret sample exactly
when the top block is invertible. -/
private theorem distinguishingGame_reduceNormalDecision (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp Bool) :
    distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary) =
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
        if A1.det = 0 then PMF.pure false else
          distinguishingGame
            (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
            adversary := by
  have herr : distinguishingGame
      (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        adversary =
      (PMF.pi fun _ : Fin n => noise).bind fun e1 =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A' =>
          (PMF.pi fun _ : Fin m => noise).bind fun e2 =>
            ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2))) := by
    simp only [distinguishingGame_eq_bind, realEnsembleErrorSecret, publicMatrixLawErrorSecret,
      pmf_norm]
  rw [herr, ← bind_split noise (PMF.uniformOfFintype (Fin n → ZMod q))
    (fun A' e1 e2 => ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2))))]
  simp only [distinguishingGame_eq_bind, realEnsemble, publicMatrixLaw, pmf_norm,
    eval_reduceNormalDecision_publicMatrix]

private theorem toReal_distinguishingGame_reduceNormalDecision (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp Bool) :
    (distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary) true).toReal =
      (1 - ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal) *
        (distinguishingGame
          (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
          adversary true).toReal := by
  rw [distinguishingGame_reduceNormalDecision, toReal_bind_ite_apply_true]

/-- With a uniform error the public matrix `[A * s + e | A]` is uniform, whatever the secret's
law. -/
private theorem bind_publicMatrix_uniform {k : ℕ} (μ : PMF (Fin n → ZMod q)) :
    (μ.bind fun s => (PMF.uniformOfFintype (Matrix (Fin k) (Fin n) (ZMod q))).bind fun A =>
      (PMF.pi fun _ : Fin k => PMF.uniformOfFintype (ZMod q)).bind fun e =>
        PMF.pure (publicMatrix A s e)) =
      PMF.uniformOfFintype (Matrix (Fin k) (Fin (n + 1)) (ZMod q)) := by
  rw [PMF.pi_uniformOfFintype]
  simp only [uniform_bind_publicMatrix, PMF.bind_const]

private theorem uniformEnsemble_eq_realEnsemble {k : ℕ} :
    uniformEnsemble (fun _ => n) (fun _ => k) (fun _ => q) 0 =
      realEnsemble (fun _ => n) (fun _ => k) (fun _ => q)
        (fun _ => PMF.uniformOfFintype (ZMod q)) 0 := by
  simp only [uniformEnsemble, realEnsemble, publicMatrixLaw, pmf_norm, bind_publicMatrix_uniform]

private theorem uniformEnsemble_eq_realEnsembleErrorSecret {k : ℕ} :
    uniformEnsemble (fun _ => n) (fun _ => k) (fun _ => q) 0 =
      realEnsembleErrorSecret (fun _ => n) (fun _ => k) (fun _ => q)
        (fun _ => PMF.uniformOfFintype (ZMod q)) 0 := by
  simp only [uniformEnsemble, realEnsembleErrorSecret, publicMatrixLawErrorSecret, pmf_norm,
    bind_publicMatrix_uniform]

/-- On real samples with an invertible top block, the search reduction recovers the secret
whenever the adversary names the error-secret sample's secret. -/
private theorem le_searchGame_reduceNormalSearch (noise : PMF (ZMod q))
    (adversary : List Bool → ProbComp (List Bool)) :
    ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A1 =>
        if A1.det = 0 then PMF.pure false else searchGameErrorSecret n m q noise adversary) true ≤
      searchGame n (n + m) q noise (reduceNormalSearch (n := n) (m := m) (q := q) adversary)
        true := by
  have herr : searchGameErrorSecret n m q noise adversary =
      (PMF.pi fun _ : Fin n => noise).bind fun e1 =>
        (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A' =>
          (PMF.pi fun _ : Fin m => noise).bind fun e2 =>
            (ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2)))).bind fun g =>
              PMF.pure (decide (g = encZModVec n q e1)) := by
    simp only [searchGameErrorSecret, pmf_norm]
  rw [herr, ← bind_split noise (PMF.uniformOfFintype (Fin n → ZMod q))
    (fun A' e1 e2 => (ProbComp.eval (adversary (encMatrix _ _ _ (publicMatrix A' e1 e2)))).bind
      fun g => PMF.pure (decide (g = encZModVec n q e1)))]
  simp only [searchGame, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun s _ =>
    PMF.bind_apply_mono_on_support _ _ fun A _ =>
      PMF.bind_apply_mono_on_support _ _ fun e _ => ?_
  split_ifs with h
  · simp
  · rw [eval_reduceNormalSearch_publicMatrix adversary A s e h, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ _ fun g _ => ?_
    simp only [PMF.pure_bind]
    rcases eq_or_ne g (encZModVec n q (topVec e)) with rfl | hg
    · simp [decodeZModVec_encZModVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
    · simp [hg]

omit [Fact (Nat.Prime q)] in
private theorem coe_toReal_game_le_one (g : Game) : (g true).toReal ≤ 1 := by
  simpa using NNReal.coe_le_coe.mpr (Game.succProbability_le_one g)

end Proofs

/-- **Finite probability step toward normal-form decision LWE** ([Peikert2016], §4.2.1, p. 23).
An adversary's error-secret decision-LWE advantage on `m` samples is bounded by
`reduceNormalDecision`'s uniform-secret advantage on `n + m` samples plus the probability that a
uniform `n × n` matrix over `ZMod q` is singular. -/
theorem decisionNormalForm {n m q : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)}
    (adversary : List Bool → ProbComp Bool) :
    Game.advantage
      (distinguishingGame
        (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        adversary)
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) adversary)
    ≤ Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) (fun _ => noise) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => n + m) (fun _ => q) 0)
        (reduceNormalDecision (n := n) (m := m) (q := q) adversary)) +
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal := by
  set G_R := distinguishingGame
    (realEnsembleErrorSecret (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0) adversary
  set G_U := distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0) adversary
  set M := PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))
  have hR := toReal_distinguishingGame_reduceNormalDecision (n := n) (m := m) noise adversary
  have hU := toReal_distinguishingGame_reduceNormalDecision (n := n) (m := m)
    (PMF.uniformOfFintype (ZMod q)) adversary
  rw [← uniformEnsemble_eq_realEnsemble, ← uniformEnsemble_eq_realEnsembleErrorSecret] at hU
  simp only [Game.coe_advantage, Game.coe_succProbability, hR, hU]
  have hδ0 : 0 ≤ (M.toOuterMeasure {A | A.det = 0}).toReal := ENNReal.toReal_nonneg
  have hδ1 := PMF.toOuterMeasure_toReal_le_one M {A | A.det = 0}
  have habs : |(G_R true).toReal - (G_U true).toReal| ≤ 1 := abs_sub_le_iff.mpr
    ⟨by linarith [coe_toReal_game_le_one G_R, @ENNReal.toReal_nonneg (G_U true)],
     by linarith [coe_toReal_game_le_one G_U, @ENNReal.toReal_nonneg (G_R true)]⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - _)]
  nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr habs)]

/-- **Finite probability step toward normal-form search LWE** ([Peikert2016], §4.2.1, p. 23).
An adversary's success probability in `searchGameErrorSecret` on `m` samples is bounded by
`reduceNormalSearch`'s success probability in uniform-secret `searchGame` on `n + m` samples plus
the probability that a uniform `n × n` matrix over `ZMod q` is singular. -/
theorem searchNormalForm {n m q : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)}
    (adversary : List Bool → ProbComp (List Bool)) :
    Game.succProbability (searchGameErrorSecret n m q noise adversary)
    ≤ Game.succProbability (searchGame n (n + m) q noise
        (reduceNormalSearch (n := n) (m := m) (q := q) adversary)) +
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
        {A | A.det = 0}).toReal := by
  have hS := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (le_searchGame_reduceNormalSearch (n := n) (m := m) noise adversary)
  rw [toReal_bind_ite_apply_true] at hS
  have hδ0 : 0 ≤ ((PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).toOuterMeasure
      {A | A.det = 0}).toReal := ENNReal.toReal_nonneg
  have hS1 := coe_toReal_game_le_one (searchGameErrorSecret n m q noise adversary)
  simp only [Game.coe_succProbability]
  nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr hS1)]

/-! ### Word-level realization and polynomial-time efficiency -/

section WordPPT

open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM.ComputableInPolyTime

private abbrev zvecEnc : List ℕ ↪ List Bool := Cslib.Complexity.ZModLinAlg.encZModVec

private def decodeNatMod (q : ℕ) (w : List Bool) : ℕ :=
  (decodeIntBin w % (q : ℤ)).toNat

private def decodeNatVec (q n : ℕ) (word : List Bool) : List ℕ :=
  let lst := (frames word).map (decodeNatMod q)
  (List.range n).map fun i => lst.getD i 0

private def decodeNatMatrix (rows cols q : ℕ) (word : List Bool) : List (List ℕ) :=
  let lstlst := (frames word).map fun r => (frames r).map (decodeNatMod q)
  (List.range rows).map fun i => (List.range cols).map fun j => (lstlst.getD i []).getD j 0

private def dotMod (q n : ℕ) (u v : List ℕ) : ℕ :=
  ((List.range n).map fun k => u.getD k 0 * v.getD k 0).sum % q

private def topBlockRows (n : ℕ) (AbRows : List (List ℕ)) : List (List ℕ) :=
  (AbRows.take n).map fun r => (r.drop 1).take n

private def bottomBlockRows (n m : ℕ) (AbRows : List (List ℕ)) : List (List ℕ) :=
  ((AbRows.drop n).take m).map fun r => (r.drop 1).take n

private def topVecNat (n : ℕ) (AbRows : List (List ℕ)) : List ℕ :=
  (AbRows.take n).map fun r => r.getD 0 0

private def bottomVecNat (n m : ℕ) (AbRows : List (List ℕ)) : List ℕ :=
  ((AbRows.drop n).take m).map fun r => r.getD 0 0

private def matNegMulMod (q n : ℕ) (A2Rows invRows : List (List ℕ)) : List (List ℕ) :=
  A2Rows.map fun rowA2 =>
    (List.range n).map fun j =>
      let colInv := (List.range n).map fun k => (invRows.getD k []).getD j 0
      (q - dotMod q n rowA2 colInv) % q

private def transformAugmentedWord (n m q : ℕ) (invRows AbRows : List (List ℕ)) : List Bool :=
  let b1 := topVecNat n AbRows
  let b2 := bottomVecNat n m AbRows
  let A'Rows := matNegMulMod q n (bottomBlockRows n m AbRows) invRows
  let Ab'Rows := (List.range m).map fun i =>
    let rowA' := A'Rows.getD i []
    let bi' := (b2.getD i 0 + dotMod q n rowA' b1) % q
    bi' :: rowA'
  encList (encList encIntBin) (Ab'Rows.map (List.map Nat.cast))

private def recoverSecretWord (n q : ℕ) (invRows AbRows : List (List ℕ))
    (guessWord : List Bool) : List Bool :=
  let e1 := decodeNatVec q n guessWord
  let b1 := topVecNat n AbRows
  let diff := (List.range n).map fun i => (b1.getD i 0 + (q - e1.getD i 0 % q)) % q
  let s := (List.range n).map fun i => dotMod q n (invRows.getD i []) diff
  encList encIntBin (s.map Nat.cast)

private def reduceNormalDecisionWord (n m q : ℕ)
    (adversary : List Bool → ProbComp Bool) (word : List Bool) : ProbComp Bool :=
  let AbRows := decodeNatMatrix (n + m) (n + 1) q word
  (invertMatrix? q n (topBlockRows n AbRows)).elim (pure false) fun invRows =>
    adversary (transformAugmentedWord n m q invRows AbRows)

private def reduceNormalSearchWord (n m q : ℕ)
    (adversary : List Bool → ProbComp (List Bool)) (word : List Bool) : ProbComp (List Bool) :=
  let AbRows := decodeNatMatrix (n + m) (n + 1) q word
  (invertMatrix? q n (topBlockRows n AbRows)).elim (pure []) fun invRows => do
    let guessWord ← adversary (transformAugmentedWord n m q invRows AbRows)
    pure (recoverSecretWord n q invRows AbRows guessWord)

/-! #### Equivalence between word-level and typed normal-form reductions -/

private lemma natCast_decodeNatMod {q : ℕ} (hq : 0 < q) (w : List Bool) :
    (decodeNatMod q w : ZMod q) = (decodeIntBin w : ZMod q) := by
  have hpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq
  have hnonneg : 0 ≤ decodeIntBin w % (q : ℤ) := Int.emod_nonneg _ hpos.ne'
  rw [decodeNatMod, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, ZMod.intCast_mod]

private lemma decodeNatVec_getD {q n : ℕ} (hq : 0 < q) (word : List Bool) (i : Fin n) :
    ((decodeNatVec q n word).getD i.val 0 : ZMod q) = decodeZModVec n q word i := by
  simp only [decodeNatVec, decodeZModVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
  cases h : (frames word)[i.val]? with
  | none => simp
  | some w => simp [natCast_decodeNatMod hq w]

private lemma decodeNatMatrix_getD {rows cols q : ℕ} (hq : 0 < q) (word : List Bool)
    (i : Fin rows) (j : Fin cols) :
    (((decodeNatMatrix rows cols q word).getD i.val []).getD j.val 0 : ZMod q) =
      decodeMatrix rows cols q word i j := by
  simp only [decodeNatMatrix, decodeMatrix, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  cases hi : (frames word)[i.val]? with
  | none => simp
  | some r =>
    simp only [Option.map_some, Option.getD_some]
    cases hj : (frames r)[j.val]? with
    | none => simp [hj]
    | some w => simp [hj, natCast_decodeNatMod hq w]

private lemma encList_map_congr {α β γ : Type} (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool)
    (f : γ → α) (g : γ → β) (l : List γ) (h : ∀ x ∈ l, enc₁ (f x) = enc₂ (g x)) :
    encList enc₁ (l.map f) = encList enc₂ (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, encList_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma encZModVec_eq_encList_intBin {k q : ℕ} (hq : 0 < q) (xs : List ℕ)
    (hlen : xs.length = k) (hlt : ∀ x ∈ xs, x < q) :
    encZModVec k q (fun i => (xs.getD i.val 0 : ZMod q)) =
      encList encIntBin (xs.map Nat.cast) := by
  have hfn : (List.ofFn fun i : Fin k => (xs.getD i.val 0 : ZMod q)) = xs.map Nat.cast := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hlt_xs : i < xs.length := by simpa [hlen] using hi
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt_xs, Option.getD_some]
  simp only [encZModVec, Function.Embedding.coeFn_mk, hfn]
  refine encList_map_congr (encZMod q) encIntBin Nat.cast Nat.cast xs fun x hx => ?_
  have : NeZero q := ⟨hq.ne'⟩
  simp only [encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hlt x hx)]

private lemma encMatrix_eq_encList_intBin {m k q : ℕ} (hq : 0 < q) (rows : List (List ℕ))
    (hlen : rows.length = m) (hcols : ∀ r ∈ rows, r.length = k)
    (hlt : ∀ r ∈ rows, ∀ x ∈ r, x < q) :
    encMatrix m k q (fun i j => ((rows.getD i.val []).getD j.val 0 : ZMod q)) =
      encList (encList encIntBin) (rows.map (List.map Nat.cast)) := by
  have hfn : (List.ofFn fun i : Fin m => List.ofFn fun j : Fin k =>
      ((rows.getD i.val []).getD j.val 0 : ZMod q)) =
        rows.map (List.map Nat.cast) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi_rows : i < rows.length := by simpa [hlen] using hi
    rw [List.getElem_ofFn, List.getElem_map]
    apply List.ext_getElem (by simp [hcols _ (List.getElem_mem hi_rows)])
    intro j hj _
    have hj_row : j < rows[i].length := by simpa [hcols _ (List.getElem_mem hi_rows)] using hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_rows,
      List.getElem?_eq_getElem hj_row]
  simp only [encMatrix, Function.Embedding.coeFn_mk, hfn]
  refine encList_map_congr (encList (encZMod q)) (encList encIntBin) (List.map Nat.cast)
    (List.map Nat.cast) rows fun r hr => ?_
  refine encList_map_congr (encZMod q) encIntBin Nat.cast Nat.cast r fun x hx => ?_
  have : NeZero q := ⟨hq.ne'⟩
  simp only [encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hlt r hr x hx)]

private lemma sum_range_mul_cast (q : ℕ) (u v : List ℕ) (n : ℕ) :
    (((List.range n).map fun k => u.getD k 0 * v.getD k 0).sum : ZMod q) =
      ∑ k : Fin n, (u.getD k.val 0 : ZMod q) * (v.getD k.val 0 : ZMod q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Nat.cast_add, Nat.cast_mul, Fin.sum_univ_castSucc, Fin.val_castSucc,
      Fin.val_last]
    rw [ih]

private lemma dotMod_cast {q n : ℕ} (u v : List ℕ) :
    (dotMod q n u v : ZMod q) =
      (fun k : Fin n => (u.getD k.val 0 : ZMod q)) ⬝ᵥ
        (fun k : Fin n => (v.getD k.val 0 : ZMod q)) := by
  unfold dotMod
  rw [ZMod.natCast_mod, sum_range_mul_cast, dotProduct]

private lemma rowsToMatrix_topBlockRows {n m q : ℕ} (hq : 0 < q) (word : List Bool) :
    rowsToMatrix n q (topBlockRows n (decodeNatMatrix (n + m) (n + 1) q word)) =
      topBlock (fun i j => decodeMatrix (n + m) (n + 1) q word i (Fin.succ j)) := by
  ext i j
  have h1 := decodeNatMatrix_getD (rows := n + m) (cols := n + 1) hq word
    (Fin.castAdd m i) j.succ
  have hi_len : i.val < (decodeNatMatrix (n + m) (n + 1) q word).length := by
    simp [decodeNatMatrix]; omega
  simp only [rowsToMatrix, topBlockRows, topBlock, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_take, i.isLt, j.isLt, ↓reduceIte,
    List.getElem?_eq_getElem hi_len, Option.map_some, Option.getD_some, List.getElem?_drop]
  simpa [List.getD_eq_getElem?_getD, hi_len, add_comm] using h1

private lemma topVecNat_getD {n m q : ℕ} (hq : 0 < q) (word : List Bool) (k : Fin n) :
    ((topVecNat n (decodeNatMatrix (n + m) (n + 1) q word)).getD k.val 0 : ZMod q) =
      topVec (fun i => decodeMatrix (n + m) (n + 1) q word i (0 : Fin (n + 1))) k := by
  have hk_len : k.val < (decodeNatMatrix (n + m) (n + 1) q word).length := by
    simp [decodeNatMatrix]; omega
  have h := decodeNatMatrix_getD (rows := n + m) (cols := n + 1) hq word (Fin.castAdd m k) 0
  simp only [topVecNat, topVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_take, k.isLt, ↓reduceIte, List.getElem?_eq_getElem hk_len,
    Option.map_some, Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, hk_len] using h

private lemma bottomVecNat_getD {n m q : ℕ} (hq : 0 < q) (word : List Bool) (i : Fin m) :
    ((bottomVecNat n m (decodeNatMatrix (n + m) (n + 1) q word)).getD i.val 0 : ZMod q) =
      bottomVec (fun i => decodeMatrix (n + m) (n + 1) q word i (0 : Fin (n + 1))) i := by
  have hi_len : n + i.val < (decodeNatMatrix (n + m) (n + 1) q word).length := by
    simp [decodeNatMatrix]
  have h := decodeNatMatrix_getD (rows := n + m) (cols := n + 1) hq word (Fin.natAdd n i) 0
  simp only [bottomVecNat, bottomVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_take, i.isLt, ↓reduceIte, List.getElem?_drop,
    List.getElem?_eq_getElem hi_len, Option.map_some, Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, hi_len] using h

private lemma bottomBlockRows_getD {n m q : ℕ} (hq : 0 < q) (word : List Bool)
    (i : Fin m) (k : Fin n) :
    (((bottomBlockRows n m (decodeNatMatrix (n + m) (n + 1) q word)).getD i.val []).getD k.val 0 :
        ZMod q) =
      bottomBlock (fun r c => decodeMatrix (n + m) (n + 1) q word r (Fin.succ c)) i k := by
  have hi_len : n + i.val < (decodeNatMatrix (n + m) (n + 1) q word).length := by
    simp [decodeNatMatrix]
  have h := decodeNatMatrix_getD (rows := n + m) (cols := n + 1) hq word
    (Fin.natAdd n i) k.succ
  simp only [bottomBlockRows, bottomBlock, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_take, i.isLt, k.isLt, ↓reduceIte, List.getElem?_drop,
    List.getElem?_eq_getElem hi_len, Option.map_some, Option.getD_some]
  simpa [List.getD_eq_getElem?_getD, hi_len, add_comm] using h

private lemma matNegMulMod_getD {n m q : ℕ} (hq : 0 < q) (word : List Bool)
    (invRows : List (List ℕ)) (i : Fin m) (j : Fin n) :
    (((matNegMulMod q n (bottomBlockRows n m (decodeNatMatrix (n + m) (n + 1) q word))
        invRows).getD i.val []).getD j.val 0 : ZMod q) =
      (-(bottomBlock (fun r c => decodeMatrix (n + m) (n + 1) q word r (Fin.succ c)) *
        rowsToMatrix n q invRows)) i j := by
  have hA2_len : (bottomBlockRows n m (decodeNatMatrix (n + m) (n + 1) q word)).length = m := by
    simp [bottomBlockRows, decodeNatMatrix]
  have hi_A2 : i.val < (bottomBlockRows n m (decodeNatMatrix (n + m) (n + 1) q word)).length := by
    simp [hA2_len]
  have hsub : ∀ {x : ℕ}, x < q → ((q - x : ℕ) : ZMod q) = -(x : ZMod q) := fun hx => by
    rw [Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]
  let u := (bottomBlockRows n m (decodeNatMatrix (n + m) (n + 1) q word))[i.val]
  let v := (List.range n).map fun k => (invRows.getD k []).getD j.val 0
  have hlhs1 :
      (((matNegMulMod q n (bottomBlockRows n m (decodeNatMatrix (n + m) (n + 1) q word))
          invRows).getD i.val []).getD j.val 0 : ZMod q) = -(dotMod q n u v : ZMod q) := by
    simp only [matNegMulMod, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi_A2, List.getElem?_range j.isLt, Option.map_some,
      Option.getD_some, ZMod.natCast_mod]
    exact hsub (Nat.mod_lt _ hq)
  have hlhs2 : -(dotMod q n u v : ZMod q) = -(∑ k : Fin n,
      (u.getD k.val 0 : ZMod q) * ((invRows.getD k.val []).getD j.val 0 : ZMod q)) := by
    rw [dotMod_cast, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [v, List.getD_eq_getElem?_getD, k.isLt]
  refine (hlhs1.trans hlhs2).trans ?_
  simp only [Matrix.neg_apply, Matrix.mul_apply, rowsToMatrix]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simpa [u, List.getD_eq_getElem?_getD, hi_A2] using bottomBlockRows_getD hq word i k

private lemma matNegMulMod_mem_lt {n m q : ℕ} (hq : 0 < q) (word : List Bool)
    (invRows : List (List ℕ)) {r : List ℕ}
    (hr : r ∈ matNegMulMod q n (bottomBlockRows n m (decodeNatMatrix (n + m) (n + 1) q word))
      invRows) :
    r.length = n ∧ ∀ x ∈ r, x < q := by
  rcases List.mem_map.mp hr with ⟨r2, _, rfl⟩
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  exact Nat.mod_lt _ hq

private lemma transformAugmentedWord_entry {n m q : ℕ} (hq : 0 < q) (word : List Bool)
    (invRows : List (List ℕ)) (i : Fin m) (j : Fin (n + 1)) :
    ((((List.range m).map fun i =>
        let rowA' := (matNegMulMod q n (bottomBlockRows n m
          (decodeNatMatrix (n + m) (n + 1) q word)) invRows).getD i []
        let bi' := ((bottomVecNat n m (decodeNatMatrix (n + m) (n + 1) q word)).getD i 0 +
          dotMod q n rowA' (topVecNat n (decodeNatMatrix (n + m) (n + 1) q word))) % q
        bi' :: rowA').getD i.val []).getD j.val 0 : ZMod q) =
      transformAugmented (rowsToMatrix n q invRows)
        (decodeMatrix (n + m) (n + 1) q word) i j := by
  let AbRows := decodeNatMatrix (n + m) (n + 1) q word
  let A'Rows := matNegMulMod q n (bottomBlockRows n m AbRows) invRows
  let b1 := topVecNat n AbRows
  let b2 := bottomVecNat n m AbRows
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [transformAugmented, transform, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
      Fin.val_zero, List.getElem?_cons_zero, ZMod.natCast_mod, Nat.cast_add, Fin.cons_zero]
    have hb2 := bottomVecNat_getD (n := n) hq word i
    simp only [List.getD_eq_getElem?_getD] at hb2
    rw [dotMod_cast]
    have hdot : (fun k : Fin n => ((A'Rows[i.val]?.getD []).getD k.val 0 : ZMod q)) ⬝ᵥ
        (fun k : Fin n => (b1.getD k.val 0 : ZMod q)) =
        (-(bottomBlock (fun r c => decodeMatrix (n + m) (n + 1) q word r (Fin.succ c)) *
          rowsToMatrix n q invRows) *ᵥ
          topVec (fun r => decodeMatrix (n + m) (n + 1) q word r (0 : Fin (n + 1)))) i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA := matNegMulMod_getD hq word invRows i k
      have hk := topVecNat_getD (m := m) hq word k
      simp only [A'Rows, AbRows, b1, List.getD_eq_getElem?_getD] at hA hk ⊢
      simp only [hA, hk]
    simp only [A'Rows, AbRows, b1] at hdot
    simp only [hb2, hdot, Pi.add_apply]
  · simp only [transformAugmented, transform, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
      Fin.val_succ, List.getElem?_cons_succ, Fin.cons_succ]
    simpa [List.getD_eq_getElem?_getD] using matNegMulMod_getD hq word invRows i j

private lemma transformAugmentedWord_eq {n m q : ℕ} (hq : 0 < q) (word : List Bool)
    (invRows : List (List ℕ)) :
    transformAugmentedWord n m q invRows (decodeNatMatrix (n + m) (n + 1) q word) =
      encMatrix m (n + 1) q
        (transformAugmented (rowsToMatrix n q invRows)
          (decodeMatrix (n + m) (n + 1) q word)) := by
  let AbRows := decodeNatMatrix (n + m) (n + 1) q word
  let A'Rows := matNegMulMod q n (bottomBlockRows n m AbRows) invRows
  let b1 := topVecNat n AbRows
  let b2 := bottomVecNat n m AbRows
  let Ab'Rows := (List.range m).map fun i =>
    let rowA' := A'Rows.getD i []
    let bi' := (b2.getD i 0 + dotMod q n rowA' b1) % q
    bi' :: rowA'
  have hA'_len : A'Rows.length = m := by
    simp [A'Rows, matNegMulMod, bottomBlockRows, AbRows, decodeNatMatrix]
  have hA'_cols : ∀ i < m, (A'Rows.getD i []).length = n := fun i hi => by
    have hi' : i < A'Rows.length := by simpa [hA'_len] using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact (matNegMulMod_mem_lt hq word invRows (List.getElem_mem hi')).1
  have hAb'_eq : (fun i j => ((Ab'Rows.getD i.val []).getD j.val 0 : ZMod q)) =
      transformAugmented (rowsToMatrix n q invRows) (decodeMatrix (n + m) (n + 1) q word) := by
    ext i j
    exact transformAugmentedWord_entry hq word invRows i j
  rw [← hAb'_eq]
  refine (encMatrix_eq_encList_intBin hq Ab'Rows (by simp [Ab'Rows]) ?_ ?_).symm
  · intro r hr
    rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    simpa [List.getD_eq_getElem?_getD] using hA'_cols i hi
  · intro r hr x hx
    rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    rcases List.mem_cons.mp hx with rfl | hx_row
    · exact Nat.mod_lt _ hq
    · have hi' : i < A'Rows.length := by simpa [hA'_len] using hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at hx_row
      exact (matNegMulMod_mem_lt hq word invRows (List.getElem_mem hi')).2 x hx_row

private lemma recoverSecretWord_eq {n m q : ℕ} (hq : 0 < q) (word guessWord : List Bool)
    (invRows : List (List ℕ)) :
    recoverSecretWord n q invRows (decodeNatMatrix (n + m) (n + 1) q word) guessWord =
      encZModVec n q
        (rowsToMatrix n q invRows *ᵥ
          (topVec (fun i => decodeMatrix (n + m) (n + 1) q word i (0 : Fin (n + 1))) -
            decodeZModVec n q guessWord)) := by
  let AbRows := decodeNatMatrix (n + m) (n + 1) q word
  let Ab := decodeMatrix (n + m) (n + 1) q word
  let e1 := decodeNatVec q n guessWord
  let b1 := topVecNat n AbRows
  let diff := (List.range n).map fun i => (b1.getD i 0 + (q - e1.getD i 0 % q)) % q
  let s := (List.range n).map fun i => dotMod q n (invRows.getD i []) diff
  have hs_vec : (fun i : Fin n => (s.getD i.val 0 : ZMod q)) =
      rowsToMatrix n q invRows *ᵥ
        (topVec (fun i => Ab i (0 : Fin (n + 1))) - decodeZModVec n q guessWord) := by
    ext i
    simp only [s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      Option.map_some, Option.getD_some]
    rw [dotMod_cast]
    simp only [Matrix.mulVec, dotProduct, rowsToMatrix, Pi.sub_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [diff, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt,
      Option.map_some, Option.getD_some, ZMod.natCast_mod, Nat.cast_add]
    have hlt : e1[k.val]?.getD 0 % q < q := Nat.mod_lt _ hq
    have hsub : ((q - e1[k.val]?.getD 0 % q : ℕ) : ZMod q) = -(decodeZModVec n q guessWord k) := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      have hk := decodeNatVec_getD hq guessWord k
      simp only [e1, List.getD_eq_getElem?_getD] at hk ⊢
      rw [hk]
    have hb1 := topVecNat_getD (m := m) hq word k
    simp only [b1, AbRows, Ab, List.getD_eq_getElem?_getD] at hb1 ⊢
    simp only [hsub, hb1, ← sub_eq_add_neg]
  rw [← hs_vec]
  refine (encZModVec_eq_encList_intBin hq s (by simp [s]) ?_).symm
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact Nat.mod_lt _ hq

private lemma invertMatrix?_topBlock_eq {n m q : ℕ} (hq : Nat.Prime q) (word : List Bool) :
    invertMatrix? q n (matrixToRows (topBlock fun i (j : Fin n) =>
      decodeMatrix (n + m) (n + 1) q word i (Fin.succ j))) =
    invertMatrix? q n (topBlockRows n (decodeNatMatrix (n + m) (n + 1) q word)) := by
  refine invertMatrix?_congr ?_
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [rowsToMatrix_matrixToRows, rowsToMatrix_topBlockRows hq.pos]

private theorem reduceNormalDecision_eq_word {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp Bool) (word : List Bool) :
    reduceNormalDecision (n := n) (m := m) (q := q) adversary word =
      reduceNormalDecisionWord n m q adversary word := by
  have hq : Nat.Prime q := Fact.out
  unfold reduceNormalDecision reduceNormalDecisionWord gaussInv?
  dsimp only
  simp only [invertMatrix?_topBlock_eq hq word]
  cases hf : invertMatrix? q n (topBlockRows n (decodeNatMatrix (n + m) (n + 1) q word)) with
  | none => rfl
  | some invRows =>
    simp only [Option.map_some, Option.elim_some]
    rw [transformAugmentedWord_eq hq.pos word invRows]

private theorem reduceNormalSearch_eq_word {n m q : ℕ} [Fact (Nat.Prime q)]
    (adversary : List Bool → ProbComp (List Bool)) (word : List Bool) :
    reduceNormalSearch (n := n) (m := m) (q := q) adversary word =
      reduceNormalSearchWord n m q adversary word := by
  have hq : Nat.Prime q := Fact.out
  unfold reduceNormalSearch reduceNormalSearchWord gaussInv?
  dsimp only
  simp only [invertMatrix?_topBlock_eq hq word]
  cases hf : invertMatrix? q n (topBlockRows n (decodeNatMatrix (n + m) (n + 1) q word)) with
  | none => rfl
  | some invRows =>
    simp only [Option.map_some, Option.elim_some]
    rw [transformAugmentedWord_eq hq.pos word invRows]
    refine congrArg (adversary _ >>= ·) (funext fun guessWord => ?_)
    rw [recoverSecretWord_eq hq.pos word guessWord invRows]

/-! #### Polynomial-time certificates for word helpers -/

@[fun_prop]
private lemma computableInPolyTime_decodeNatMod :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeNatMod p.1 p.2)
      (encProd encNat encBits) encNat :=
  intBin_emodNat' (computableInPolyTime_decodeIntBin.comp (snd encNat encBits))
    (fst encNat encBits)

@[fun_prop]
private lemma computableInPolyTime_decodeNatVec :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => decodeNatVec p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) encBits) zvecEnc := by
  unfold decodeNatVec
  have hlst : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => (frames p.2).map (decodeNatMod p.1.1))
      (encProd (encProd encNat encUnary) encBits) zvecEnc :=
    mapWith computableInPolyTime_decodeNatMod (fst _ _).fst'
      (computableInPolyTime_frames.comp (snd _ _))
  refine mapWithInput (range.comp (fst _ _).snd') ?_
  exact listGetDWithInput (hlst.comp (fst _ _)) (snd _ _) 0

@[fun_prop]
private lemma computableInPolyTime_decodeNatMatrix :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => decodeNatMatrix p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encNat) encBits) (encList zvecEnc) := by
  unfold decodeNatMatrix
  let base := encProd (encProd (encProd encUnary encUnary) encNat) encBits
  have hrow : ComputableInPolyTime
      (fun q : ℕ × List Bool => (frames q.2).map (decodeNatMod q.1))
      (encProd encNat encBits) zvecEnc :=
    mapWith computableInPolyTime_decodeNatMod (fst encNat encBits)
      (computableInPolyTime_frames.comp (snd encNat encBits))
  have hll : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool =>
        (frames p.2).map fun r => (frames r).map (decodeNatMod p.1.2))
      base (encList zvecEnc) :=
    mapWith hrow (fst _ _).snd' (computableInPolyTime_frames.comp (snd _ _))
  refine mapWithInput (range.comp (fst _ _).fst'.fst') ?_
  refine mapWithInput (range.comp (fst _ _).fst'.fst'.snd') ?_
  let outer := encProd base encUnary
  have hgetRow : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × List Bool) × ℕ) × ℕ =>
        ((frames p.1.1.2).map fun r => (frames r).map (decodeNatMod p.1.1.1.2)).getD p.1.2 [])
      (encProd outer encUnary) zvecEnc :=
    listGetDWithInput (hll.comp (fst base encUnary |>.comp (fst outer encUnary)))
      ((snd base encUnary).comp (fst outer encUnary)) []
  exact listGetDWithInput hgetRow (snd outer encUnary) 0

@[fun_prop]
private lemma computableInPolyTime_dotMod :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ => dotMod p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat encUnary) zvecEnc) zvecEnc) encNat := by
  unfold dotMod
  let base := encProd (encProd (encProd encNat encUnary) zvecEnc) zvecEnc
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ =>
        (List.range p.1.1.2).map fun k => p.1.2.getD k 0 * p.2.getD k 0)
      base (encList encNat) := by
    refine mapWithInput (range.comp (fst _ _).fst'.snd') ?_
    have hu := listGetDWithInput ((fst base encUnary).fst'.snd') (snd base encUnary) 0
    have hv := listGetDWithInput ((fst base encUnary).snd') (snd base encUnary) 0
    exact binary_mul' hu hv
  have hsum : ComputableInPolyTime List.sum (encList encNat) encNat := by fun_prop
  exact binary_mod' (hsum.comp hlist) (fst _ _).fst'.fst'

@[fun_prop]
private lemma computableInPolyTime_topBlockRows :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => topBlockRows p.1 p.2)
      (encProd encUnary (encList zvecEnc)) (encList zvecEnc) := by
  unfold topBlockRows
  refine mapWithInput (listTakeWithInput (snd encUnary (encList zvecEnc))
    (fst encUnary (encList zvecEnc))) ?_
  have hr := snd (encProd encUnary (encList zvecEnc)) zvecEnc
  have hn := (fst (encProd encUnary (encList zvecEnc)) zvecEnc).fst'
  exact listTakeWithInput (listDropWithInput hr (const 1)) hn

@[fun_prop]
private lemma computableInPolyTime_bottomBlockRows :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => bottomBlockRows p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList zvecEnc)) (encList zvecEnc) := by
  unfold bottomBlockRows
  refine mapWithInput
    (listTakeWithInput (listDropWithInput (snd _ _) (fst _ _).fst') (fst _ _).snd') ?_
  exact listTakeWithInput (listDropWithInput (snd _ _) (const 1)) (fst _ _).fst'.fst'

@[fun_prop]
private lemma computableInPolyTime_topVecNat :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => topVecNat p.1 p.2)
      (encProd encUnary (encList zvecEnc)) zvecEnc := by
  unfold topVecNat
  refine mapWithInput (listTakeWithInput (snd _ _) (fst _ _)) ?_
  exact listGetDWithInput (snd _ _) (const 0) 0

@[fun_prop]
private lemma computableInPolyTime_bottomVecNat :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℕ) => bottomVecNat p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList zvecEnc)) zvecEnc := by
  unfold bottomVecNat
  refine mapWithInput
    (listTakeWithInput (listDropWithInput (snd _ _) (fst _ _).fst') (fst _ _).snd') ?_
  exact listGetDWithInput (snd _ _) (const 0) 0

private lemma computableInPolyTime_matNegMulMod :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℕ)) × List (List ℕ) => matNegMulMod p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat encUnary) (encList zvecEnc)) (encList zvecEnc))
      (encList zvecEnc) := by
  unfold matNegMulMod
  refine mapWithInput (fst _ _).snd' ?_
  refine mapWithInput (range.comp (fst _ _).fst'.fst'.snd') ?_
  let ctx := encProd (encProd (encProd (encProd (encProd encNat encUnary) (encList zvecEnc))
    (encList zvecEnc)) zvecEnc) encUnary
  have hcol : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List ℕ)) × List (List ℕ)) × List ℕ) × ℕ =>
        (List.range q.1.1.1.1.2).map fun k => (q.1.1.2.getD k []).getD q.2 0)
      ctx zvecEnc := by
    refine mapWithInput (range.comp (fst _ _).fst'.fst'.fst'.snd') ?_
    have hkrow := listGetDWithInput ((fst ctx encUnary).fst'.fst'.snd') (snd ctx encUnary) []
    exact listGetDWithInput hkrow (fst ctx encUnary).snd' 0
  have hq : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List ℕ)) × List (List ℕ)) × List ℕ) × ℕ => q.1.1.1.1.1)
      ctx encNat :=
    (fst _ _).fst'.fst'.fst'.fst'
  have hn : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List ℕ)) × List (List ℕ)) × List ℕ) × ℕ => q.1.1.1.1.2)
      ctx encUnary :=
    (fst _ _).fst'.fst'.fst'.snd'
  have hr2 : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List ℕ)) × List (List ℕ)) × List ℕ) × ℕ => q.1.2)
      ctx zvecEnc :=
    (fst _ _).snd'
  have hdot := computableInPolyTime_dotMod.comp (((hq.prod hn).prod hr2).prod hcol)
  exact binary_mod' (binary_sub' hq hdot) hq

private lemma computableInPolyTime_encIntMatrix :
    ComputableInPolyTime (fun rows : List (List ℕ) =>
        encList (encList encIntBin) (rows.map (List.map Nat.cast)))
      (encList zvecEnc) encBits := by
  have hrow : ComputableInPolyTime (List.map (Nat.cast : ℕ → ℤ))
      zvecEnc (encList encIntBin) :=
    map intBin_natCast
  have hmat : ComputableInPolyTime (List.map (List.map (Nat.cast : ℕ → ℤ)))
      (encList zvecEnc) (encList (encList encIntBin)) :=
    map hrow
  exact encoding_comp hmat

private lemma computableInPolyTime_transformAugmentedWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List (List ℕ)) =>
        transformAugmentedWord p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd (encList zvecEnc) (encList zvecEnc))) encBits := by
  unfold transformAugmentedWord
  refine computableInPolyTime_encIntMatrix.comp ?_
  let base := encProd (encProd (encProd encUnary encUnary) encNat)
    (encProd (encList zvecEnc) (encList zvecEnc))
  have hn := (fst (encProd (encProd encUnary encUnary) encNat)
    (encProd (encList zvecEnc) (encList zvecEnc))).fst'.fst'
  have hm := (fst (encProd (encProd encUnary encUnary) encNat)
    (encProd (encList zvecEnc) (encList zvecEnc))).fst'.snd'
  have hq := (fst (encProd (encProd encUnary encUnary) encNat)
    (encProd (encList zvecEnc) (encList zvecEnc))).snd'
  have hinv := (snd (encProd (encProd encUnary encUnary) encNat)
    (encProd (encList zvecEnc) (encList zvecEnc))).fst'
  have hAb := (snd (encProd (encProd encUnary encUnary) encNat)
    (encProd (encList zvecEnc) (encList zvecEnc))).snd'
  have hA2 := computableInPolyTime_bottomBlockRows.comp ((hn.prod hm).prod hAb)
  have hA' := computableInPolyTime_matNegMulMod.comp (((hq.prod hn).prod hA2).prod hinv)
  refine mapWithInput (range.comp hm) ?_
  have hrowA' := listGetDWithInput (hA'.comp (fst base encUnary)) (snd base encUnary) []
  have hb1 := computableInPolyTime_topVecNat.comp
    ((hn.comp (fst base encUnary)).prod (hAb.comp (fst base encUnary)))
  have hb2 := listGetDWithInput
    (computableInPolyTime_bottomVecNat.comp
      (((hn.comp (fst base encUnary)).prod (hm.comp (fst base encUnary))).prod
        (hAb.comp (fst base encUnary)))) (snd base encUnary) 0
  have hdot := computableInPolyTime_dotMod.comp
    ((((hq.comp (fst base encUnary)).prod (hn.comp (fst base encUnary))).prod hrowA').prod hb1)
  have hbi' := binary_mod' (binary_add' hb2 hdot) (hq.comp (fst base encUnary))
  exact (cons encNat).comp (hbi'.prod hrowA')

private lemma computableInPolyTime_recoverSecretWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) × List Bool =>
        recoverSecretWord p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encProd encUnary encNat)
        (encProd (encList zvecEnc) (encList zvecEnc))) encBits) encBits := by
  unfold recoverSecretWord
  have hvec : ComputableInPolyTime (List.map (Nat.cast : ℕ → ℤ))
      zvecEnc (encList encIntBin) :=
    map intBin_natCast
  refine (encoding_comp hvec).comp ?_
  let p1 := encProd (encProd encUnary encNat) (encProd (encList zvecEnc) (encList zvecEnc))
  let base := encProd p1 encBits
  have hn := (fst p1 encBits).fst'.fst'
  have hq := (fst p1 encBits).fst'.snd'
  have hinv := (fst p1 encBits).snd'.fst'
  have hAb := (fst p1 encBits).snd'.snd'
  have he1 := computableInPolyTime_decodeNatVec.comp ((hq.prod hn).prod (snd p1 encBits))
  have hb1 := computableInPolyTime_topVecNat.comp (hn.prod hAb)
  have hdiff : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) × List Bool =>
        (List.range p.1.1.1).map fun i =>
          ((topVecNat p.1.1.1 p.1.2.2).getD i 0 +
            (p.1.1.2 - (decodeNatVec p.1.1.2 p.1.1.1 p.2).getD i 0 % p.1.1.2)) % p.1.1.2)
      base zvecEnc := by
    refine mapWithInput (range.comp hn) ?_
    have hb1i := listGetDWithInput (hb1.comp (fst base encUnary)) (snd base encUnary) 0
    have he1i := listGetDWithInput (he1.comp (fst base encUnary)) (snd base encUnary) 0
    have hqp := hq.comp (fst base encUnary)
    exact binary_mod' (binary_add' hb1i (binary_sub' hqp (binary_mod' he1i hqp))) hqp
  refine mapWithInput (range.comp hn) ?_
  have hrow := listGetDWithInput (hinv.comp (fst base encUnary)) (snd base encUnary) []
  exact computableInPolyTime_dotMod.comp
    ((((hq.comp (fst base encUnary)).prod (hn.comp (fst base encUnary))).prod hrow).prod
      (hdiff.comp (fst base encUnary)))

/-! #### Public `IsPPTOn` / `IsPPT` reduction certificates -/

private lemma computableInPolyTime_decodeNatAb {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime
      (fun a => decodeNatMatrix (n a + m a) (n a + 1) (q a) (word a))
      input (encList zvecEnc) :=
  computableInPolyTime_decodeNatMatrix.comp
    ((((unary_add' hn hm).prod (unary_add' hn (const 1))).prod hq).prod hword)

private lemma computableInPolyTime_topBlockInv? {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hAb : ComputableInPolyTime
      (fun a => decodeNatMatrix (n a + m a) (n a + 1) (q a) (word a))
      input (encList zvecEnc)) :
    ComputableInPolyTime
      (fun a => invertMatrix? (q a) (n a)
        (topBlockRows (n a) (decodeNatMatrix (n a + m a) (n a + 1) (q a) (word a))))
      input (encSilentOption (encList zvecEnc)) :=
  computableInPolyTime_invertMatrix?.comp
    ((hq.prod hn).prod (computableInPolyTime_topBlockRows.comp (hn.prod hAb)))

/-- The finite normal-form Decision-LWE reduction `reduceNormalDecision` runs in uniform strict PPT
for any efficient parameter family and efficient adversary. -/
theorem isPPTOn_reduceNormalDecision {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} [∀ a, Fact (Nat.Prime (q a))]
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    {adversary : α → List Bool → ProbComp Bool}
    (hadversary : IsPPTOn (encProd input encBits) encBool fun p => adversary p.1 p.2)
    {word : α → List Bool} (hword : ComputableInPolyTime word input encBits) :
    IsPPTOn input encBool (fun a =>
      reduceNormalDecision (n := n a) (m := m a) (q := q a) (adversary a) (word a)) := by
  have heq : ∀ a, ProbComp.eval
      (reduceNormalDecision (n := n a) (m := m a) (q := q a) (adversary a) (word a)) =
      ProbComp.eval (reduceNormalDecisionWord (n a) (m a) (q a) (adversary a) (word a)) :=
    fun a => congrArg ProbComp.eval (reduceNormalDecision_eq_word (adversary a) (word a))
  refine IsPPTOn.congr ?_ (fun a => (heq a).symm)
  have hAb := computableInPolyTime_decodeNatAb hn hm hq hword
  have hinv := computableInPolyTime_topBlockInv? hn hq hAb
  refine IsPPTOn.optionElim hinv (ComputableInPolyTime.isPPTOn (const false)) ?_
  have hword' : ComputableInPolyTime
      (fun p : α × List (List ℕ) =>
        transformAugmentedWord (n p.1) (m p.1) (q p.1) p.2
          (decodeNatMatrix (n p.1 + m p.1) (n p.1 + 1) (q p.1) (word p.1)))
      (encProd input (encList zvecEnc)) encBits := by
    have h := computableInPolyTime_transformAugmentedWord.comp
      ((((hn.comp (fst _ _)).prod (hm.comp (fst _ _))).prod (hq.comp (fst _ _))).prod
        ((snd _ _).prod (hAb.comp (fst _ _))))
    simpa only [Function.comp_def] using h
  exact hadversary.preprocess ((fst _ _).prod hword')

/-- Parameterized `IsPPT` certificate for `reduceNormalDecision`. -/
theorem isPPT_reduceNormalDecision {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    {adversary : ℕ → List Bool → ProbComp Bool}
    (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (fun κ word =>
      reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ) word) :=
  (isPPTOn_reduceNormalDecision (n := fun p : ℕ × List Bool => n p.1)
    (m := fun p : ℕ × List Bool => m p.1) (q := fun p : ℕ × List Bool => q p.1)
    (hn.comp (fst encUnary encBits)) (hm.comp (fst encUnary encBits))
    (hq.comp (fst encUnary encBits))
    (adversary := fun p : ℕ × List Bool => adversary p.1)
    (hadversary.on.preprocess
      (((fst (encProd encUnary encBits) encBits).fst').prod (snd _ _)))
    (snd encUnary encBits)).isPPT

private lemma computableInPolyTime_recoverSecretAt {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} {word : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hAb : ComputableInPolyTime
      (fun a => decodeNatMatrix (n a + m a) (n a + 1) (q a) (word a))
      input (encList zvecEnc)) :
    ComputableInPolyTime
      (fun pair : (α × List (List ℕ)) × List Bool =>
        recoverSecretWord (n pair.1.1) (q pair.1.1) pair.1.2
          (decodeNatMatrix (n pair.1.1 + m pair.1.1) (n pair.1.1 + 1) (q pair.1.1)
            (word pair.1.1))
          pair.2)
      (encProd (encProd input (encList zvecEnc)) encBits) encBits := by
  let ctx := encProd input (encList zvecEnc)
  have hfst : ComputableInPolyTime (fun p : (α × List (List ℕ)) × List Bool => p.1.1)
      (encProd ctx encBits) input :=
    (fst input (encList zvecEnc)).comp (fst ctx encBits)
  have h := computableInPolyTime_recoverSecretWord.comp
    ((((hn.comp hfst).prod (hq.comp hfst)).prod
      (((snd input (encList zvecEnc)).comp (fst ctx encBits)).prod (hAb.comp hfst))).prod
      (snd ctx encBits))
  simpa only [Function.comp_def] using h

private lemma isPPTOn_reduceNormalSearch_some {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    {adversary : α → List Bool → ProbComp (List Bool)}
    (hadversary : IsPPTOn (encProd input encBits) encBits fun p => adversary p.1 p.2)
    {word : α → List Bool}
    (hAb : ComputableInPolyTime
      (fun a => decodeNatMatrix (n a + m a) (n a + 1) (q a) (word a))
      input (encList zvecEnc)) :
    IsPPTOn (encProd input (encList zvecEnc)) encBits (fun p => do
      let guessWord ← adversary p.1 (transformAugmentedWord (n p.1) (m p.1) (q p.1) p.2
        (decodeNatMatrix (n p.1 + m p.1) (n p.1 + 1) (q p.1) (word p.1)))
      pure (recoverSecretWord (n p.1) (q p.1) p.2
        (decodeNatMatrix (n p.1 + m p.1) (n p.1 + 1) (q p.1) (word p.1)) guessWord)) := by
  let ctx := encProd input (encList zvecEnc)
  have hword' : ComputableInPolyTime
      (fun p : α × List (List ℕ) =>
        transformAugmentedWord (n p.1) (m p.1) (q p.1) p.2
          (decodeNatMatrix (n p.1 + m p.1) (n p.1 + 1) (q p.1) (word p.1)))
      ctx encBits := by
    have h := computableInPolyTime_transformAugmentedWord.comp
      ((((hn.comp (fst input (encList zvecEnc))).prod
        (hm.comp (fst input (encList zvecEnc)))).prod
        (hq.comp (fst input (encList zvecEnc)))).prod
        ((snd input (encList zvecEnc)).prod (hAb.comp (fst input (encList zvecEnc)))))
    simpa only [Function.comp_def] using h
  have hcall : IsPPTOn ctx encBits fun p =>
      adversary p.1 (transformAugmentedWord (n p.1) (m p.1) (q p.1) p.2
        (decodeNatMatrix (n p.1 + m p.1) (n p.1 + 1) (q p.1) (word p.1))) :=
    hadversary.preprocess ((fst input (encList zvecEnc)).prod hword')
  have hrec := computableInPolyTime_recoverSecretAt hn hq hAb
  exact IsPPTOn.bind_with hcall hrec.isPPTOn

/-- The finite normal-form Search-LWE reduction `reduceNormalSearch` runs in uniform strict PPT
for any efficient parameter family and efficient adversary. -/
theorem isPPTOn_reduceNormalSearch {α : Type} {input : α ↪ List Bool}
    {n m q : α → ℕ} [∀ a, Fact (Nat.Prime (q a))]
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    {adversary : α → List Bool → ProbComp (List Bool)}
    (hadversary : IsPPTOn (encProd input encBits) encBits fun p => adversary p.1 p.2)
    {word : α → List Bool} (hword : ComputableInPolyTime word input encBits) :
    IsPPTOn input encBits (fun a =>
      reduceNormalSearch (n := n a) (m := m a) (q := q a) (adversary a) (word a)) := by
  have heq : ∀ a, ProbComp.eval
      (reduceNormalSearch (n := n a) (m := m a) (q := q a) (adversary a) (word a)) =
      ProbComp.eval (reduceNormalSearchWord (n a) (m a) (q a) (adversary a) (word a)) :=
    fun a => congrArg ProbComp.eval (reduceNormalSearch_eq_word (adversary a) (word a))
  refine IsPPTOn.congr ?_ (fun a => (heq a).symm)
  dsimp only [reduceNormalSearchWord]
  have hAb := computableInPolyTime_decodeNatAb hn hm hq hword
  have hinv := computableInPolyTime_topBlockInv? hn hq hAb
  exact IsPPTOn.optionElim hinv (ComputableInPolyTime.isPPTOn (const []))
    (isPPTOn_reduceNormalSearch_some hn hm hq hadversary hAb)

/-- Parameterized `IsPPT` certificate for `reduceNormalSearch`. -/
theorem isPPT_reduceNormalSearch {n m q : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    {adversary : ℕ → List Bool → ProbComp (List Bool)}
    (hadversary : IsPPT encBits adversary) :
    IsPPT encBits (fun κ word =>
      reduceNormalSearch (n := n κ) (m := m κ) (q := q κ) (adversary κ) word) :=
  (isPPTOn_reduceNormalSearch (n := fun p : ℕ × List Bool => n p.1)
    (m := fun p : ℕ × List Bool => m p.1) (q := fun p : ℕ × List Bool => q p.1)
    (hn.comp (fst encUnary encBits)) (hm.comp (fst encUnary encBits))
    (hq.comp (fst encUnary encBits))
    (adversary := fun p : ℕ × List Bool => adversary p.1)
    (hadversary.on.preprocess
      (((fst (encProd encUnary encBits) encBits).fst').prod (snd _ _)))
    (snd encUnary encBits)).isPPT

end WordPPT

/-! ### Asymptotic normal-form hardness reductions -/

/-- **Asymptotic normal-form Decision-LWE reduction** ([Peikert2016], §4.2.1, p. 23).
If standard uniform-secret Decision LWE on `n + m` samples is computationally indistinguishable
from uniform and a uniform `n × n` matrix over `ZMod q` is singular with negligible probability,
then error-secret Decision LWE on `m` samples is indistinguishable from uniform. -/
theorem decisionNormalForm_indistinguishable {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hsing : Negligible fun κ => Real.toNNReal
      ((PMF.uniformOfFintype (Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (q κ)))).toOuterMeasure
        {A | A.det = 0}).toReal)
    (hLWE : ComputationallyIndistinguishable
      (realEnsemble n (fun κ => n κ + m κ) q noise)
      (uniformEnsemble n (fun κ => n κ + m κ) q)) :
    ComputationallyIndistinguishable
      (realEnsembleErrorSecret n m q noise) (uniformEnsemble n m q) := by
  intro adversary hadversary
  let red : Distinguisher := fun κ word =>
    reduceNormalDecision (n := n κ) (m := m κ) (q := q κ) (adversary κ) word
  have hred : IsPPT encBool red := isPPT_reduceNormalDecision hn hm hq hadversary
  have hsource := hLWE red hred
  refine negligible_of_le (hsource.add hsing) fun κ => ?_
  rw [← NNReal.coe_le_coe, Pi.add_apply, NNReal.coe_add, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  simpa [red, realEnsembleErrorSecret, uniformEnsemble, realEnsemble] using
    decisionNormalForm (n := n κ) (m := m κ) (q := q κ) (noise := noise κ) (adversary κ)

/-- **Asymptotic normal-form Search-LWE reduction** ([Peikert2016], §4.2.1, p. 23).
If no uniform PPT adversary solves uniform-secret Search LWE on `n + m` samples with non-negligible
probability and `n × n` matrix singularity is negligible, then error-secret Search LWE on `m`
samples is also hard against every uniform PPT adversary. -/
theorem searchNormalForm_negligible {n m q : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hsing : Negligible fun κ => Real.toNNReal
      ((PMF.uniformOfFintype (Matrix (Fin (n κ)) (Fin (n κ)) (ZMod (q κ)))).toOuterMeasure
        {A | A.det = 0}).toReal)
    (hSearch : ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
      IsPPT encBits adversary →
        Negligible fun κ =>
          Game.succProbability (searchGame (n κ) (n κ + m κ) (q κ) (noise κ) (adversary κ))) :
    ∀ adversary : ℕ → List Bool → ProbComp (List Bool),
      IsPPT encBits adversary →
        Negligible fun κ =>
          Game.succProbability
            (searchGameErrorSecret (n κ) (m κ) (q κ) (noise κ) (adversary κ)) := by
  intro adversary hadversary
  let red : ℕ → List Bool → ProbComp (List Bool) := fun κ word =>
    reduceNormalSearch (n := n κ) (m := m κ) (q := q κ) (adversary κ) word
  have hred : IsPPT encBits red := isPPT_reduceNormalSearch hn hm hq hadversary
  have hsource := hSearch red hred
  refine negligible_of_le (hsource.add hsing) fun κ => ?_
  rw [← NNReal.coe_le_coe, Pi.add_apply, NNReal.coe_add, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  simpa [red] using
    searchNormalForm (n := n κ) (m := m κ) (q := q κ) (noise := noise κ) (adversary κ)

end Cslib.Crypto.PrimeLWE
