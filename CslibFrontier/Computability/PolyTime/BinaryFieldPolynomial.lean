/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.BinaryField
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.CoeffList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.Blocks
import Mathlib.Data.List.GetD

/-!
# Evaluation of multivariate polynomials in binary field coordinates

A term carries a coefficient word and the list of its factor indices. Repeated indices
give powers, so the encoded size charges for each factor. The evaluator takes an explicit
multiplication table and variable words. Missing variables have value zero.
The intended client is the constraint comparison in `Cslib.PCP.affineProximityOracleCheck`,
which evaluates the constraint on the ordered labeling replies followed by the sampled point.
See #12028 for the underlying affine verifier.

## Main results

* `Cslib.BinaryField.fieldOfBits_evalPolynomialWords`: evaluation agrees with the represented
  multivariate polynomial.
* `Cslib.BinaryField.computableInPolyTime_evalPolynomialWords`: evaluation takes polynomial
  time in the explicit table, term list and variable words.
* `Cslib.BinaryField.polynomialOfTerms_ofCoefficients`: converting constant-first coefficients
  to terms represents the corresponding polynomial in one chosen variable.
* `Cslib.BinaryField.polynomialOfTerms_mulTerms`: multiplying two lists of terms represents the
  product in the same basis.
-/

public section

namespace Cslib.BinaryField

open BitString Module Turing.MultiTapeTM ComputableInPolyTime

/-- One coefficient and the variable indices of its factors, with multiplicity. -/
structure PolynomialTerm where
  /-- The coefficient in binary basis order. -/
  coefficient : List Bool
  /-- One binary-encoded variable index per factor occurrence. -/
  factors : List ℕ

namespace PolynomialTerm

/-- A delimited coefficient word followed by the concatenation of individually delimited
variable index words, each in least-significant-bit-first binary. The index words occupy
the rest of the encoding. -/
enc_structure enc : PolynomialTerm where
  coefficient : encBits, factors : (encList encNat)

private def evalWord (table : List (List (List Bool))) (values : List (List Bool))
    (term : PolynomialTerm) : List Bool :=
  term.factors.foldl (fun acc i => fieldMul table acc (values.getD i []))
    (listXor table.length [term.coefficient])

private theorem polyTime_evalWord {α : Type} {input : α ↪ List Bool}
    {table : α → List (List (List Bool))} {values : α → List (List Bool)}
    {term : α → PolynomialTerm}
    (htable : ComputableInPolyTime table input encTable)
    (hvalues : ComputableInPolyTime values input (encList encBits))
    (hterm : ComputableInPolyTime term input enc) :
    ComputableInPolyTime (fun a => evalWord (table a) (values a) (term a)) input encBits := by
  unfold evalWord
  let context := encProd encTable (encList encBits)
  let stepInput := encProd (encProd context encBits) encNat
  have hcontext := (fst (encProd context encBits) encNat).fst'
  have htable' := (fst encTable (encList encBits)).comp hcontext
  have hvalues' := (snd encTable (encList encBits)).comp hcontext
  have hacc := (fst (encProd context encBits) encNat).snd'
  have hindex := snd (encProd context encBits) encNat
  have hstep : ComputableInPolyTime
      (fun p : ((List (List (List Bool)) × List (List Bool)) × List Bool) × ℕ =>
        fieldMul p.1.1.1 p.1.2 (p.1.1.2.getD p.2 [])) stepInput encBits :=
    computableInPolyTime_fieldMul' htable' hacc (listGetD_binary [] hvalues' hindex)
  have hwidth := (length_list (encList encBits)).comp htable
  have hinit : ComputableInPolyTime (fun a => listXor (table a).length [(term a).coefficient])
      input encBits := by fun_prop
  refine foldlWith_inv (step := fun p acc i => fieldMul p.1 acc (p.2.getD i []))
    (htable.prod hvalues) (enc_factors_polyTime hterm)
    hinit hstep (fun a word => word.length = (table a).length)
    (fun a => length_listXor _ _) (fun a _ i _ _ => length_fieldMul _ _ _)
    hwidth.polyBounded_length ?_
  intro a word hword
  simp only [encBits_apply, hword, Function.comp_apply, encUnary_apply, List.length_replicate,
    le_refl]

end PolynomialTerm

/-- Evaluate the list of terms using the supplied multiplication table. Replies and coefficients
are interpreted as basis coordinates, with missing bits treated as zero. -/
def evalPolynomialWords (table : List (List (List Bool))) (terms : List PolynomialTerm)
    (values : List (List Bool)) : List Bool :=
  listXor table.length (terms.map (PolynomialTerm.evalWord table values))

/-- The evaluator returns one bit per row of the multiplication table. -/
theorem length_evalPolynomialWords (table : List (List (List Bool))) (terms : List PolynomialTerm)
    (values : List (List Bool)) : (evalPolynomialWords table terms values).length = table.length :=
  length_listXor _ _

/-- The polynomial represented by the term list in the supplied ordered basis. -/
noncomputable def polynomialOfTerms {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (terms : List PolynomialTerm) : MvPolynomial ℕ F :=
  (terms.map fun term =>
    MvPolynomial.C (fieldOfBits B term.coefficient) * (term.factors.map MvPolynomial.X).prod).sum

/-- Identify the polynomial of a term list by its decoded coefficients and factor indices. -/
theorem polynomialOfTerms_eq_sum {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (terms : List PolynomialTerm) :
    polynomialOfTerms B terms =
      (terms.map fun term =>
        MvPolynomial.C (fieldOfBits B term.coefficient) *
          (term.factors.map MvPolynomial.X).prod).sum := by
  simp only [polynomialOfTerms]

/-- Concatenating term lists represents the sum of their polynomials. -/
theorem polynomialOfTerms_flatMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) {α : Type*} (rows : List α) (terms : α → List PolynomialTerm) :
    polynomialOfTerms B (rows.flatMap terms) =
      (rows.map fun row => polynomialOfTerms B (terms row)).sum := by
  simp only [polynomialOfTerms_eq_sum, List.sum_map_flatMap]

/-- Turn constant-first coefficients into terms in one variable. The term for degree `i`
contains `i` copies of the binary variable index. -/
def PolynomialTerm.ofCoefficients (index : ℕ) (coefficients : List (List Bool)) :
    List PolynomialTerm :=
  coefficients.zipIdx.map fun (coefficient, degree) =>
    ⟨coefficient, List.replicate degree index⟩

/-- The converted terms represent the coefficient-list polynomial in the chosen variable. -/
theorem polynomialOfTerms_ofCoefficients {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (index : ℕ) (coefficients : List (List Bool)) :
    polynomialOfTerms B (PolynomialTerm.ofCoefficients index coefficients) =
      Polynomial.aeval (MvPolynomial.X index)
        (Polynomial.ofCoeffList (coefficients.map (fieldOfBits B))) := by
  let X : MvPolynomial ℕ F := MvPolynomial.X index
  have hsum (offset : ℕ) :
      ((coefficients.zipIdx offset).map fun (word, degree) =>
        MvPolynomial.C (fieldOfBits B word) * X ^ degree).sum =
      X ^ offset * Polynomial.aeval X
        (Polynomial.ofCoeffList (coefficients.map (fieldOfBits B))) := by
    induction coefficients generalizing offset with
    | nil => simp
    | cons word rest ih =>
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.map_cons,
        Polynomial.ofCoeffList_cons, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      simp only [MvPolynomial.algebraMap_eq, pow_succ]
      ring
  rw [polynomialOfTerms_eq_sum]
  simpa only [PolynomialTerm.ofCoefficients, List.map_map, Function.comp_def, List.map_replicate,
    List.prod_replicate, pow_zero, one_mul, X] using hsum 0

/-- Expanding the powers into repeated variable indices takes polynomial time in the input
coefficient list and the binary variable index. -/
theorem computableInPolyTime_ofCoefficients {I : Type} {enc : I ↪ List Bool}
    {index : I → ℕ} {coefficients : I → List (List Bool)}
    (hindex : ComputableInPolyTime index enc encNat)
    (hcoefficients : ComputableInPolyTime coefficients enc (encList encBits)) :
    ComputableInPolyTime (fun a => PolynomialTerm.ofCoefficients (index a) (coefficients a))
      enc (encList PolynomialTerm.enc) := by
  let entry := encProd encBits encUnary
  have hentry := snd encNat entry
  have hstep : ComputableInPolyTime
      (fun p : ℕ × (List Bool × ℕ) => (⟨p.2.1, List.replicate p.2.2 p.1⟩ : PolynomialTerm))
      (encProd encNat entry) PolynomialTerm.enc :=
    PolynomialTerm.enc_mk_polyTime ((fst encBits encUnary).comp hentry)
      (replicate ((snd encBits encUnary).comp hentry) (fst encNat entry))
  unfold PolynomialTerm.ofCoefficients
  exact mapWith hstep hindex ((zipIdx encBits).comp hcoefficients)

/-- Multiply two term lists in the supplied multiplication table. One term is emitted per
pair, with multiplied coefficients and concatenated factor lists. -/
def mulTerms (table : List (List (List Bool))) (left right : List PolynomialTerm) :
    List PolynomialTerm :=
  left.flatMap fun a => right.map fun b =>
    ⟨fieldMul table a.coefficient b.coefficient, a.factors ++ b.factors⟩

/-- In the basis represented by the table, the output represents the product of the inputs. -/
theorem polynomialOfTerms_mulTerms {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Basis (Fin n) (ZMod 2) F} {table : List (List (List Bool))}
    (htable : IsMulTable B table) (left right : List PolynomialTerm) :
    polynomialOfTerms B (mulTerms table left right) =
      polynomialOfTerms B left * polynomialOfTerms B right := by
  rw [mulTerms, polynomialOfTerms_flatMap]
  simp only [polynomialOfTerms_eq_sum, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [fieldOfBits_fieldMul htable, List.map_append, List.prod_append, map_mul]
  ac_rfl

/-- Pairwise multiplication is polynomial-time in the explicit table and both framed lists. -/
@[fun_prop]
theorem computableInPolyTime_mulTerms {I : Type} {enc : I ↪ List Bool}
    {table : I → List (List (List Bool))} {left right : I → List PolynomialTerm}
    (htable : ComputableInPolyTime table enc encTable)
    (hleft : ComputableInPolyTime left enc (encList PolynomialTerm.enc))
    (hright : ComputableInPolyTime right enc (encList PolynomialTerm.enc)) :
    ComputableInPolyTime (fun a => mulTerms (table a) (left a) (right a))
      enc (encList PolynomialTerm.enc) := by
  let e := PolynomialTerm.enc
  let context := encProd encTable e
  have hfirst := (fst context e).snd'
  have hsecond := snd context e
  have hpair : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × PolynomialTerm) × PolynomialTerm =>
        (⟨fieldMul p.1.1 p.1.2.coefficient p.2.coefficient, p.1.2.factors ++ p.2.factors⟩ :
          PolynomialTerm)) (encProd context e) e :=
    PolynomialTerm.enc_mk_polyTime
      (computableInPolyTime_fieldMul' (fst context e).fst'
        (PolynomialTerm.enc_coefficient_polyTime hfirst)
        (PolynomialTerm.enc_coefficient_polyTime hsecond))
      (listAppend' (PolynomialTerm.enc_factors_polyTime hfirst)
        (PolynomialTerm.enc_factors_polyTime hsecond))
  let params := encProd encTable (encList e)
  have hfixed := fst params e
  have hrow := mapWith hpair (hfixed.fst'.prod (snd params e)) hfixed.snd'
  exact flatMapWith
    (f := fun p => p.1.2.map fun b =>
      (⟨fieldMul p.1.1 p.2.coefficient b.coefficient, p.2.factors ++ b.factors⟩ : PolynomialTerm))
    (par := fun a => (table a, right a)) (list := left) hrow (htable.prod hright) hleft

/-- Under the multiplication-table specification, the evaluator computes the represented
multivariate polynomial on the decoded inputs. An out-of-range variable has value zero. -/
theorem fieldOfBits_evalPolynomialWords {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Basis (Fin n) (ZMod 2) F} {table : List (List (List Bool))}
    (htable : IsMulTable B table) (terms : List PolynomialTerm) (values : List (List Bool)) :
    fieldOfBits B (evalPolynomialWords table terms values) =
      MvPolynomial.eval (fun i => fieldOfBits B (values.getD i []))
        (polynomialOfTerms B terms) := by
  rw [evalPolynomialWords, htable.1, fieldOfBits_listXor, polynomialOfTerms_eq_sum, map_list_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  rw [PolynomialTerm.evalWord, fieldOfBits_foldl_fieldMul htable, htable.1, fieldOfBits_listXor,
    map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map]
  simp only [List.map_singleton, List.sum_singleton, Function.comp_def, MvPolynomial.eval_X]

/-- The evaluator's word computation takes polynomial time in the explicit inputs. The clock
charges for each factor occurrence and for reading each binary index. -/
theorem computableInPolyTime_evalPolynomialWords {α : Type} {input : α ↪ List Bool}
    {table : α → List (List (List Bool))} {terms : α → List PolynomialTerm}
    {values : α → List (List Bool)}
    (htable : ComputableInPolyTime table input encTable)
    (hterms : ComputableInPolyTime terms input (encList PolynomialTerm.enc))
    (hvalues : ComputableInPolyTime values input (encList encBits)) :
    ComputableInPolyTime (fun a => evalPolynomialWords (table a) (terms a) (values a))
      input encBits := by
  unfold evalPolynomialWords
  have hin := fst input PolynomialTerm.enc
  have hterm := PolynomialTerm.polyTime_evalWord (htable.comp hin) (hvalues.comp hin)
    (snd input PolynomialTerm.enc)
  have hwords := mapWith hterm id' hterms
  have hwidth := (length_list (encList encBits)).comp htable
  fun_prop

end Cslib.BinaryField
