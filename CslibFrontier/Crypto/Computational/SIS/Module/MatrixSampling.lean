/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Tactic.RealizePPT

/-!
# Native structured module matrices

Private total implementations realize the existing `ModuleSIS.encodeMatrix` representation for
arbitrary positive binary moduli and sample its exact structured uniform law for power-of-two
moduli `2 ^ w`. Dimensions and sampling width are unary; coefficient lists and the deterministic
modulus are binary. Every input entry and output frame is charged. Polynomial coefficients are
sampled independently before rotation-block expansion; expanded scalar entries are not independent.
This is original implementation and sampling algebra.

## Main results

* `exists_computableInPolyTime_encodeModuleMatrix`: canonical native rectangular expansion.
* `exists_isPPTOn_sampleEncodedModuleMatrix`: exact sampling of the encoded structured matrix law
  for power-of-two moduli `2 ^ w`.

The canonical expansion identity requires a positive modulus, including one. Zero dimensions
and width are permitted. Exact sampling here is restricted to moduli `2 ^ w`; see
`CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling` for arbitrary positive binary
moduli. These results supply no seed compression, rejection policy or security claim, and do not
implement the entire randomized encryption scheme.
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM Probability ProbComp

private abbrev MatrixCoefficients := List (List (List ℕ))

/-- Block matrix dimensions `(rows, cols)` of a structured module matrix. -/
private structure BlockGrid where
  /-- Number of block rows. -/
  rows : ℕ
  /-- Number of block columns. -/
  cols : ℕ

private enc_structure encBlockGrid : BlockGrid where
  rows : encUnary,
  cols : encUnary

/-- Structural dimensions of a module matrix: block grid and ring degree. -/
private structure ModuleShape where
  /-- Block-matrix dimensions. -/
  grid : BlockGrid
  /-- Polynomial ring degree. -/
  deg : ℕ

private enc_structure encModuleShape : ModuleShape where
  grid : encBlockGrid,
  deg : encUnary

/-- Expansion parameters for a structured module matrix: unary shape and binary modulus. -/
private structure MatrixParams where
  /-- Unary block dimensions and ring degree. -/
  shape : ModuleShape
  /-- Binary modulus. -/
  modulus : ℕ

private enc_structure encMatrixParams : MatrixParams where
  shape : encModuleShape,
  modulus : encNat

/-- Sampling parameters for a structured module matrix: unary shape and unary bit width. -/
private structure SamplerParams where
  /-- Unary block dimensions and ring degree. -/
  shape : ModuleShape
  /-- Unary coefficient bit width for modulus `2 ^ bitWidth`. -/
  bitWidth : ℕ

private enc_structure encSamplerParams : SamplerParams where
  shape : encModuleShape,
  bitWidth : encUnary

private abbrev matrixCoefficientEncoding : MatrixCoefficients ↪ List Bool :=
  encList (encList (encList encNat))

/-- Input to structured-matrix expansion: parameters and polynomial coefficient arrays. -/
private structure ExpandInput where
  /-- Unary dimensions and binary modulus. -/
  params : MatrixParams
  /-- Nested polynomial coefficient lists. -/
  coeffs : MatrixCoefficients

private enc_structure encExpandInput : ExpandInput where
  params : encMatrixParams,
  coeffs : matrixCoefficientEncoding

/-- Outer-loop state during matrix expansion: expansion input paired with a scalar row index. -/
private structure RowStep where
  /-- Expansion parameters and coefficients. -/
  input : ExpandInput
  /-- Expanded scalar row index. -/
  row : ℕ

private enc_structure encRowStep : RowStep where
  input : encExpandInput,
  row : encUnary

/-- Inner-loop state during matrix expansion: outer-loop state paired with a scalar column index. -/
private structure CellStep where
  /-- Expansion input and scalar row index. -/
  step : RowStep
  /-- Expanded scalar column index. -/
  col : ℕ

private enc_structure encCellStep : CellStep where
  step : encRowStep,
  col : encUnary

/-- Ring degree and binary modulus for a negacyclic rotation residue lookup. -/
private structure RotMod where
  /-- Unary ring degree. -/
  deg : ℕ
  /-- Binary modulus. -/
  modulus : ℕ

private enc_structure encRotMod : RotMod where
  deg : encUnary,
  modulus : encNat

/-- Within-block row and column indices for a negacyclic rotation residue lookup. -/
private structure RotIdx where
  /-- Row index modulo the ring degree. -/
  row : ℕ
  /-- Column index modulo the ring degree. -/
  col : ℕ

private enc_structure encRotIdx : RotIdx where
  row : encUnary,
  col : encUnary

/-- Polynomial coefficients paired with within-block row and column indices. -/
private structure RotQuery where
  /-- Binary polynomial coefficients. -/
  coeffs : List ℕ
  /-- Within-block coordinates. -/
  idx : RotIdx

private enc_structure encRotQuery : RotQuery where
  coeffs : (encList encNat),
  idx : encRotIdx

/-- Full input to `rotationResidue`. -/
private structure RotInput where
  /-- Ring degree and binary modulus. -/
  mod : RotMod
  /-- Polynomial coefficients and within-block coordinates. -/
  query : RotQuery

private enc_structure encRotInput : RotInput where
  mod : encRotMod,
  query : encRotQuery

private def rotationResidue (n q : ℕ) (a : List ℕ) (r s : ℕ) : ℕ :=
  let value : ℤ := (a.getD (if s ≤ r then r - s else n + r - s) 0 : ℕ)
  ((if s ≤ r then value else -value) % (q : ℤ)).toNat

private theorem rotationResidue_polyTime :
    ComputableInPolyTime
      (fun a : RotInput =>
        rotationResidue a.mod.deg a.mod.modulus a.query.coeffs a.query.idx.row a.query.idx.col)
      encRotInput encNat := by
  fun_prop [rotationResidue]

private def expandedRows (d k n q : ℕ) (a : MatrixCoefficients) : List (List ℕ) :=
  (List.range (d * n)).map fun i => (List.range (k * n)).map fun j =>
    rotationResidue n q ((a.getD (i / n) []).getD (j / n) []) (i % n) (j % n)

private theorem expandedRows_polyTime :
    ComputableInPolyTime
      (fun a : ExpandInput =>
        expandedRows a.params.shape.grid.rows a.params.shape.grid.cols a.params.shape.deg
          a.params.modulus a.coeffs)
      encExpandInput (encList (encList encNat)) := by
  have hpre : ComputableInPolyTime
      (fun p : CellStep =>
        RotInput.mk ⟨p.step.input.params.shape.deg, p.step.input.params.modulus⟩
          ⟨(p.step.input.coeffs.getD (p.step.row / p.step.input.params.shape.deg) []).getD
              (p.col / p.step.input.params.shape.deg) [],
            ⟨p.step.row % p.step.input.params.shape.deg,
              p.col % p.step.input.params.shape.deg⟩⟩)
      encCellStep encRotInput := by
    fun_prop
  have hpack : ComputableInPolyTime
      (fun ((inp, r), c) => CellStep.mk ⟨inp, r⟩ c)
      (encProd (encProd encExpandInput encUnary) encUnary) encCellStep :=
    .of_eq fun ((inp, r), c) => by
      simp only [encCellStep_apply, encCellStepFields, encRowStep_apply, encRowStepFields,
        encProd_apply]
  unfold expandedRows
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
  · fun_prop
  · apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · fun_prop
    · exact (rotationResidue_polyTime.comp hpre).comp hpack

private def expandedWord (a : ExpandInput) : List Bool :=
  encList (encList encNat)
    (expandedRows a.params.shape.grid.rows a.params.shape.grid.cols a.params.shape.deg
      a.params.modulus a.coeffs)

private theorem expandedWord_polyTime :
    ComputableInPolyTime expandedWord encExpandInput encBits :=
  expandedRows_polyTime.of_enc_eq fun _ => rfl

private def expandInputOfTuple :
    ((((ℕ × ℕ) × ℕ) × ℕ) × MatrixCoefficients) → ExpandInput
  | ((((d, k), n), q), coeffs) => ⟨⟨⟨⟨d, k⟩, n⟩, q⟩, coeffs⟩

private theorem expandInputOfTuple_polyTime :
    ComputableInPolyTime expandInputOfTuple
      (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat)
        (encList (encList (encList encNat)))) encExpandInput :=
  .of_eq fun ((((d, k), n), q), coeffs) => by
    simp only [expandInputOfTuple, encExpandInput_apply, encExpandInputFields,
      encMatrixParams_apply, encMatrixParamsFields, encModuleShape_apply, encModuleShapeFields,
      encBlockGrid_apply, encBlockGridFields, matrixCoefficientEncoding, encProd_apply]

private theorem rotationResidue_ofFn {n q : ℕ} (hq : 0 < q)
    (a : Fin n → ZMod q) (r s : Fin n) :
    rotationResidue n q (List.ofFn fun i => (a i).val) r.val s.val =
      (rotMatrix a r s).val := by
  let : NeZero q := ⟨hq.ne'⟩
  unfold rotationResidue rotMatrix
  simp only [Matrix.of_apply]
  split_ifs with h
  · rw [List.getD_ofFn_of_lt _ (by omega)]
    have hv := congrArg Int.toNat (ZMod.val_intCast (n := q)
      ((a ⟨r.val - s.val, by omega⟩).val : ℤ))
    simpa only [Int.toNat_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] using hv.symm
  · rw [List.getD_ofFn_of_lt _ (by omega)]
    have hv := congrArg Int.toNat (ZMod.val_intCast (n := q)
      (-((a ⟨n + r.val - s.val, by omega⟩).val : ℤ)))
    simpa only [Int.toNat_natCast, Int.cast_neg, Int.cast_natCast,
      ZMod.natCast_zmod_val] using hv.symm

private theorem expandedWord_ofFn {d k n q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)) :
    expandedWord ⟨⟨⟨⟨d, k⟩, n⟩, q⟩,
      List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val⟩ =
      ModuleSIS.encodeMatrix A := by
  unfold expandedWord expandedRows ModuleSIS.encodeMatrix SIS.encodeMatrix
  simp only [List.map_range_eq_ofFn]
  congr 1
  congr 1 with i : 1
  congr 1 with j : 1
  change rotationResidue n q
    (((List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val).getD
      (finProdFinEquiv.symm i).1.val []).getD (finProdFinEquiv.symm j).1.val [])
    (finProdFinEquiv.symm i).2.val (finProdFinEquiv.symm j).2.val = _
  simp only [List.getD_ofFn]
  exact rotationResidue_ofFn hq _ _ _

/-- One total native implementation of the existing rectangular structured-matrix codec.
The modulus and all coefficients are binary, the three dimensions unary, and the runtime
charges the complete nested input. Positivity is only a canonical-interpretation hypothesis. -/
theorem exists_computableInPolyTime_encodeModuleMatrix :
    ∃ expand : ((((ℕ × ℕ) × ℕ) × ℕ) × List (List (List ℕ))) → List Bool,
      ComputableInPolyTime expand
        (encProd (encProd (encProd (encProd encUnary encUnary) encUnary) encNat)
          (encList (encList (encList encNat)))) encBits ∧
      ∀ (d k n q : ℕ) (_hq : 0 < q)
        (A : Matrix (Fin d) (Fin k) (Fin n → ZMod q)),
        expand ((((d, k), n), q),
          List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) =
          ModuleSIS.encodeMatrix A :=
  ⟨fun p => expandedWord (expandInputOfTuple p),
    expandedWord_polyTime.comp expandInputOfTuple_polyTime,
    fun _ _ _ _ hq A => expandedWord_ofFn hq A⟩

private noncomputable def sampledMatrixWord (a : SamplerParams) : ProbComp (List Bool) :=
  (fun coefficients => expandedWord ⟨⟨a.shape, 2 ^ a.bitWidth⟩, coefficients⟩) <$>
    OracleComp.replicate a.shape.grid.rows
      (OracleComp.replicate a.shape.grid.cols
        (OracleComp.replicate a.shape.deg (sampleBinaryNat a.bitWidth)))

private theorem sampledMatrixWord_ppt :
    IsPPTOn encSamplerParams encBits sampledMatrixWord := by
  have _ : ComputableInPolyTime
      (fun p : SamplerParams × MatrixCoefficients =>
        expandedWord ⟨⟨p.1.shape, 2 ^ p.1.bitWidth⟩, p.2⟩)
      (encProd encSamplerParams matrixCoefficientEncoding) encBits :=
    expandedWord_polyTime.comp (by fun_prop)
  realize_ppt [sampledMatrixWord]

private theorem eval_matrixCoefficients (d k n w : ℕ) :
    ProbComp.eval (OracleComp.replicate d
      (OracleComp.replicate k (OracleComp.replicate n (sampleBinaryNat w)))) =
      (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
        (fun A => List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) :=
  eval_replicate_of_uniform d _ _ (eval_replicate_replicate_sampleBinaryNat k n w)

private theorem sampledMatrixWord_eval (d k n w : ℕ) :
    ProbComp.eval (sampledMatrixWord ⟨⟨⟨d, k⟩, n⟩, w⟩) =
      (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
        ModuleSIS.encodeMatrix := by
  rw [sampledMatrixWord, ProbComp.eval_map, eval_matrixCoefficients, PMF.map_comp]
  congr 1 with A : 1
  exact expandedWord_ofFn (by positivity) A

private def samplerParamsOfTuple : (((ℕ × ℕ) × ℕ) × ℕ) → SamplerParams
  | (((d, k), n), w) => ⟨⟨⟨d, k⟩, n⟩, w⟩

private theorem samplerParamsOfTuple_polyTime :
    ComputableInPolyTime samplerParamsOfTuple
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encSamplerParams :=
  .of_eq fun (((d, k), n), w) => by
    simp only [samplerParamsOfTuple, encSamplerParams_apply, encSamplerParamsFields,
      encModuleShape_apply, encModuleShapeFields, encBlockGrid_apply, encBlockGridFields,
      encProd_apply]

/-- An exact strict-PPT sampler for the existing structured module-matrix encoding at power-of-two
moduli `2 ^ w` (for arbitrary positive binary moduli, see
`CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling`). All three dimensions and the
bit width `w` are unary runtime inputs. The `d*k*n` independent coefficients are expanded into
rotation blocks; the expanded scalar entries are not independent. -/
theorem exists_isPPTOn_sampleEncodedModuleMatrix :
    ∃ sample : (((ℕ × ℕ) × ℕ) × ℕ) → ProbComp (List Bool),
      IsPPTOn (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encBits sample ∧
      ∀ (d k n w : ℕ),
        ProbComp.eval (sample (((d, k), n), w)) =
          (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
            ModuleSIS.encodeMatrix :=
  ⟨fun p => sampledMatrixWord (samplerParamsOfTuple p),
    sampledMatrixWord_ppt.preprocess samplerParamsOfTuple_polyTime, sampledMatrixWord_eval⟩

end Cslib.Crypto
