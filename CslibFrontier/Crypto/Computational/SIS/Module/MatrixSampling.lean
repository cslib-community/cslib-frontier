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

/-- Sampling parameters for a structured module matrix: unary dimensions and unary bit width. -/
private structure SamplerParams where
  /-- Number of block rows (unary). -/
  rows : ℕ
  /-- Number of block columns (unary). -/
  cols : ℕ
  /-- Polynomial ring degree (unary). -/
  deg : ℕ
  /-- Unary coefficient bit width for modulus `2 ^ bitWidth`. -/
  bitWidth : ℕ

/-- Purely private right-nested `encProd` layout of `SamplerParams`:
`(rows, (cols, (deg, bitWidth)))` encoded with `encUnary`, `encUnary`, `encUnary`, `encUnary`. -/
private enc_structure encSamplerParams : SamplerParams where
  rows : encUnary, cols : encUnary, deg : encUnary, bitWidth : encUnary

private abbrev matrixCoefficientEncoding : MatrixCoefficients ↪ List Bool :=
  encList (encList (encList encNat))

/-- Input to structured-matrix expansion: unary dimensions, binary modulus, and coefficients. -/
private structure ExpandInput where
  /-- Number of block rows (unary). -/
  rows : ℕ
  /-- Number of block columns (unary). -/
  cols : ℕ
  /-- Polynomial ring degree (unary). -/
  deg : ℕ
  /-- Binary modulus. -/
  modulus : ℕ
  /-- Nested polynomial coefficient lists. -/
  coeffs : MatrixCoefficients

/-- Purely private right-nested `encProd` layout of `ExpandInput`:
`(rows, (cols, (deg, (modulus, coeffs))))` encoded with `encUnary`, `encUnary`, `encUnary`,
`encNat`, and `matrixCoefficientEncoding`. -/
private enc_structure encExpandInput : ExpandInput where
  rows : encUnary, cols : encUnary, deg : encUnary, modulus : encNat,
  coeffs : matrixCoefficientEncoding

private def rotationResidue (n q : ℕ) (a : List ℕ) (r s : ℕ) : ℕ :=
  let value : ℤ := (a.getD (if s ≤ r then r - s else n + r - s) 0 : ℕ)
  ((if s ≤ r then value else -value) % (q : ℤ)).toNat

private def expandedRows (d k n q : ℕ) (a : MatrixCoefficients) : List (List ℕ) :=
  (List.range (d * n)).map fun i => (List.range (k * n)).map fun j =>
    rotationResidue n q ((a.getD (i / n) []).getD (j / n) []) (i % n) (j % n)

private theorem expandedRows_polyTime :
    ComputableInPolyTime
      (fun a : ExpandInput => expandedRows a.rows a.cols a.deg a.modulus a.coeffs)
      encExpandInput (encList (encList encNat)) := by
  realize_ppt [expandedRows, rotationResidue]

private def expandedWord (a : ExpandInput) : List Bool :=
  encList (encList encNat) (expandedRows a.rows a.cols a.deg a.modulus a.coeffs)

private theorem expandedWord_polyTime :
    ComputableInPolyTime expandedWord encExpandInput encBits :=
  expandedRows_polyTime.of_enc_eq fun _ => rfl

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
    expandedWord ⟨d, k, n, q,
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
  ⟨fun ((((d, k), n), q), coeffs) => expandedWord ⟨d, k, n, q, coeffs⟩,
    expandedWord_polyTime.comp (by realize_ppt),
    fun _ _ _ _ hq A => expandedWord_ofFn hq A⟩

private noncomputable def sampledMatrixWord (a : SamplerParams) : ProbComp (List Bool) :=
  (fun coefficients => expandedWord ⟨a.rows, a.cols, a.deg, 2 ^ a.bitWidth, coefficients⟩) <$>
    OracleComp.replicate a.rows
      (OracleComp.replicate a.cols (OracleComp.replicate a.deg (sampleBinaryNat a.bitWidth)))

private theorem sampledMatrixWord_ppt :
    IsPPTOn encSamplerParams encBits sampledMatrixWord := by
  have _ := expandedWord_polyTime
  realize_ppt [sampledMatrixWord]

private theorem eval_matrixCoefficients (d k n w : ℕ) :
    ProbComp.eval (OracleComp.replicate d
      (OracleComp.replicate k (OracleComp.replicate n (sampleBinaryNat w)))) =
      (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
        (fun A => List.ofFn fun i => List.ofFn fun j => List.ofFn fun l => (A i j l).val) :=
  eval_replicate_of_uniform d _ _ (eval_replicate_replicate_sampleBinaryNat k n w)

private theorem sampledMatrixWord_eval (d k n w : ℕ) :
    ProbComp.eval (sampledMatrixWord ⟨d, k, n, w⟩) =
      (PMF.uniformOfFintype (Matrix (Fin d) (Fin k) (Fin n → ZMod (2 ^ w)))).map
        ModuleSIS.encodeMatrix := by
  rw [sampledMatrixWord, ProbComp.eval_map, eval_matrixCoefficients, PMF.map_comp]
  congr 1 with A : 1
  exact expandedWord_ofFn (by positivity) A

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
  ⟨fun (((d, k), n), w) => sampledMatrixWord ⟨d, k, n, w⟩,
    sampledMatrixWord_ppt.preprocess (by realize_ppt), sampledMatrixWord_eval⟩

end Cslib.Crypto
