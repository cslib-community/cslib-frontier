/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.AlternantDualWeight
import CslibFrontier.Foundations.Data.Code.AlternantMultipliers
import CslibFrontier.Foundations.Data.Code.AlternantRepresentation
import CslibFrontier.Foundations.Data.Code.BCHExamples
import CslibFrontier.Foundations.Data.Code.ConcatenatedBursts
import CslibFrontier.Foundations.Data.Code.ConcatenatedSimplexExample
import CslibFrontier.Foundations.Data.Code.CyclicMultiplicationRegister
import CslibFrontier.Foundations.Data.Code.ExtendedGRSSystematic
import CslibFrontier.Foundations.Data.Code.GRSResidueChecks
import CslibFrontier.Foundations.Data.Code.GRSShortSyndromes
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonTransforms
import CslibFrontier.Foundations.Data.Code.ProductCode
import CslibFrontier.Foundations.Data.Code.ProjectiveGRSTransforms
import CslibFrontier.Foundations.Data.Code.ReedMullerDual
import CslibFrontier.Foundations.Data.Code.RothConcatenatedParameters
import CslibFrontier.Foundations.Data.Code.RothLempel
import CslibFrontier.Foundations.Data.Code.RothLengthFifteen
import CslibFrontier.Foundations.Data.Code.SystematicCyclic
import CslibFrontier.Foundations.Data.Code.TraceCode
import CslibFrontier.Foundations.Data.Matrix.CauchyRecognition
import CslibFrontier.Foundations.Data.Matrix.CauchyTriangularArray
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentSplittingField
import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzUchiyama

/-!
# Reed–Solomon and related codes in Roth’s Chapter 5

These entries record the cited endpoints added by the chapter formalization.
-/

register_result "roth-five-three-shifted-carlitz-uchiyama" where
  title := "A shifted character-sum bound and a counterexample to Roth’s printed version"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [Cslib.NumberTheory.norm_sum_mulShift_traceAddChar_eval_le,
    Cslib.NumberTheory.exists_counterexample_roth_five_three]
  review := .recorded
  scope := "The correction tests the polynomial multiplied by the nonzero character shift. For \
    the printed hypothesis, the GF(16) example has norm 16 and bound 12. The source \
    comparison is Roth (2006), Chapter 5, Theorem 5.3, pp. 179–180."

register_result "roth-concatenated-simplex-example" where
  title := "The length-42 binary simplex concatenation and its optimal distance"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.2; Example 5.3",
      locator := "Ch. 5, §5.4, pp. 155–156, Figure 5.3; Ch. 5, §5.4, p. 157" }
  ]
  theorems := [Cslib.Code.rothSimplexConcat_word_mem,
    Cslib.Code.rothSimplexConcat_parameters,
    Cslib.Code.minDist_le_of_binary_length_forty_two]
  review := .recorded
  scope := "The displayed word belongs to the construction in the power basis of GF(8). The \
    code has parameters [42,6,20], and binary linear codes of length 42 and dimension 6 \
    have minimum distance at most 20."

register_result "roth-length-fifteen-check-matrix" where
  title := "The printed binary check matrix at length fifteen"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.4",
      locator := "Ch. 5, §5.5, p. 159" }
  ]
  theorems := [Cslib.Code.basisExpand_rothFifteen_grsParityCheck,
    Cslib.Code.parityCheckCode_rothFifteenCheckMatrix,
    Cslib.Code.rothFifteenCheckMatrix_parameters]
  review := .recorded
  scope := "The entries match the power-basis expansion over the binary field with modulus \
    X⁴+X+1. Its kernel has dimension at least seven and exact distance five."

register_result "roth-narrow-alternant-dual-distance" where
  title := "The narrow-sense primitive alternant dual distance bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Corollary 5.5",
      locator := "Ch. 5, Notes to §5.5, p. 181" }
  ]
  theorems := [Cslib.Code.le_minDist_orthogonal_alternantCode_narrow]
  review := .recorded
  scope := "The natural ceiling expresses the real lower endpoint of the source weight window."

register_result "roth-lempel-distance-criterion" where
  title := "Roth–Lempel determinants and an even-field MDS construction"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.3(1–2); Problem 5.3(5)",
      locator := "Ch. 5, Problems, pp. 164–165; Ch. 5, Problems, p. 165" }
  ]
  theorems := [Cslib.Code.det_rothLempelCheckMinor,
    Cslib.Code.rothLempel_parameters_iff,
    Cslib.Code.triplyExtendedRS_parameters]
  review := .recorded
  scope := "The determinant factors through a Vandermonde determinant. Subset-sum avoidance \
    characterizes the MDS case, and the triply extended even-field code has length q+2 \
    and distance four."

register_result "grs-projective-locator-transform" where
  title := "Fractional linear changes of GRS locators preserve the code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.4(1), locator change; Problem 5.4(2–3)",
      locator := "Ch. 5, Problems, p. 165" }
  ]
  theorems := [Cslib.Code.parityCheckCode_grsProjectiveParityCheck_mobius,
    Cslib.Code.grsProjectiveParityCheck_finite]
  review := .recorded
  scope := "The projective locator is finite or infinity. A nonsingular two-by-two change of \
    coordinates gives the transformed locators and multiplier factors. Affine changes \
    and inversion are special cases."

register_result "grs-lagrange-vandermonde-generator" where
  title := "Inverse Vandermonde and systematic check identities"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.6; Problem 5.7",
      locator := "Ch. 5, Problems, pp. 166–167" }
  ]
  theorems := [Cslib.Code.inv_vandermonde_transpose_eq_lagrange,
    Cslib.Code.inv_vandermonde_transpose_apply_last,
    Cslib.Code.grsParityCheck_mul_inv_vandermonde_transpose,
    Cslib.Code.mem_grsParityCheck_iff_smul_nodalWeight,
    Cslib.Code.parityCheckCode_grsParityCheck_eq_range_inv_vandermonde_transpose]
  review := .recorded
  scope := "The inverse uses increasing coefficient order for the Lagrange polynomials. \
    Applying the normalized check matrix selects the first coordinates, so the last \
    inverse columns generate the kernel. The transpose convention turns these into the \
    source generator rows."

register_result "grs-infinity-cauchy-systematic-block" where
  title := "Extended Cauchy blocks with infinity outside the information set"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.9(1–2)",
      locator := "Ch. 5, Problems, pp. 168–169" }
  ]
  theorems := [Cslib.Code.exists_extendedGRS_systematic_eq,
    Cslib.Code.exists_extendedCauchy_of_extendedGRS_systematic,
    Cslib.Code.isTotallyRegular_extendedCauchy_parityBlock]
  review := .recorded
  scope := "The two matrix-range formulas specialize to distinct projective locators, with \
    infinity in the parity block and positive dimension. Total regularity uses distinct \
    finite nodes on both sides and nonzero scales."

register_result "cauchy-reciprocal-small-minors" where
  title := "Recognizing scaled Cauchy matrices by reciprocal minors"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.9(3)",
      locator := "Ch. 5, Problems, p. 169" }
  ]
  theorems := [Cslib.ForMathlib.Matrix.exists_extendedCauchy_of_reciprocal_minors,
    Cslib.ForMathlib.Matrix.reciprocal_extendedCauchy_minors]
  review := .recorded
  scope := "The converse requires at least two rows and two columns. Otherwise the small-minor \
    hypotheses can be vacuous and the field can have too few distinct locators."

register_result "roth-triangular-cauchy-minors" where
  title := "The minors of the triangular root-of-unity array are nonsingular"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.10",
      locator := "Ch. 5, Problems, p. 169" }
  ]
  theorems := [Cslib.ForMathlib.Matrix.det_rothTriangularArray_ne_zero]
  review := .recorded
  scope := "The array uses reciprocals of one minus powers of a primitive root. The statement \
    covers every square minor supported within the triangle."

register_result "grs-polynomial-residue-checks" where
  title := "Polynomial residue and interpolation checks for GRS codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.11",
      locator := "Ch. 5, Problems, pp. 169–171" }
  ]
  theorems := [Cslib.Code.exists_constant_eval_ne_zero,
    Cslib.Code.dvd_sub_mul_grsResidueColumn,
    Cslib.Code.mem_grsParityCheck_iff_residueCheck_eq_zero,
    Cslib.Code.mem_grsParityCheck_iff_weighted_residueCheck_eq_zero,
    Cslib.Code.mem_grsParityCheck_iff_dvd_weighted_residueCheck,
    Cslib.Code.mem_grsParityCheck_iff_dvd_interpolate,
    Cslib.Code.mem_grsParityCheck_iff_dvd_sum_nodal_erase,
    Cslib.Code.mem_alternantCode_iff_residueCheck_eq_zero]
  corollaries := [Polynomial.coeff_divByMonic_X_sub_C]
  review := .recorded
  scope := "An additive constant makes the check polynomial nonvanishing on the stated locator \
    range. Divided differences give weighted residue checks, and interpolation gives \
    the nodal product divisibility form. The coefficient formula in part (2) uses \
    the linear-divisor coefficient lemma with the scalar and sign from the column. \
    The residue representative uses the sign \
    specified by the polynomial inverse identity."

register_result "grs-short-error-erasure-formulas" where
  title := "Closed-form checks for small error and erasure patterns"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.12; Problem 5.13",
      locator := "Ch. 5, Problems, p. 171; Ch. 5, Problems, pp. 171–172" }
  ]
  theorems := [Cslib.Code.grsSyndrome_one_error,
    Cslib.Code.grsSyndrome_two_erasures,
    Cslib.Code.grsSyndrome_one_error_one_erasure]
  review := .recorded
  scope := "The formulas use the normalized syndrome and zero-filled erasure coordinates. \
    Distinct locators and a nonzero error value ensure the indicated divisions are \
    defined."

register_result "roth-normalized-length-nine-word" where
  title := "The normalized length-nine Reed–Solomon word"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.14",
      locator := "Ch. 5, Problems, p. 172" }
  ]
  theorems := [Cslib.Code.exists_orderOf_nine_galoisField,
    Cslib.Code.rootGenerator_normalized_length_nine,
    Cslib.Code.mem_normalized_length_nine_roth_word]
  review := .recorded
  scope := "GF(64) contains an element of order nine. The generator records the consecutive \
    roots, and the displayed word satisfies the checks. The ordinary parity and \
    evaluation representations give the locator and multiplier conventions."

register_result "roth-normalized-length-seventeen-generator" where
  title := "The splitting degree and generator at length seventeen"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.15",
      locator := "Ch. 5, Problems, p. 172" }
  ]
  theorems := [Cslib.finrank_splittingField_X_pow_17_sub_one]
  corollaries := [Cslib.Code.rootGenerator_normalized_length_seventeen]
  review := .recorded
  scope := "The splitting field has degree eight over the binary field, and the \
    length-seventeen normalized generator is the product of the two prescribed monic \
    linear factors."

register_result "roth-polynomial-encoding-registers" where
  title := "The multiply and remainder registers for cyclic encoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Figure 5.1; Problem 5.16",
      locator := "Ch. 5, §5.3, p. 153; Ch. 5, Problems, p. 172" }
  ]
  theorems := [Cslib.Code.CyclicMultiplicationRegister.output_messageInput_eq_coeff]
  corollaries := [Cslib.Code.SystematicCyclic.foldl_step_eq_modByMonic]
  review := .recorded
  scope := "The feed-forward register emits the descending coefficients of the product. The \
    remainder register uses the negative of the displayed feedback state."

register_result "roth-concatenation-product-structure" where
  title := "Linear concatenation and the product-code construction"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.17; Product codes as concatenations",
      locator := "Ch. 5, Problems, p. 172; Ch. 5, Notes to §5.4, pp. 178–179" }
  ]
  theorems := [Cslib.Code.finrank_linearConcatCode]
  corollaries := [Cslib.Code.linearConcatCode_span_eq_productCode]
  review := .recorded
  scope := "Linear concatenation is defined as a submodule map. For the product-code identity, \
    the first code gives the outer coordinate set, so the array indexing is transposed \
    relative to Roth’s display."

register_result "roth-full-space-inner-code-weights" where
  title := "All the block-uniform weights occur with a full-space inner code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.18",
      locator := "Ch. 5, Problems, p. 173" }
  ]
  theorems := [Cslib.Code.exists_hammingNorm_reedSolomon_concat_eq]
  review := .recorded
  scope := "The ordinary evaluation code of positive dimension contains the all-ones word, as \
    does the narrow-sense Reed–Solomon code in the source. A full-space inner encoder \
    realizes every block weight."

register_result "roth-length-forty-five-concatenation" where
  title := "The length-45 quaternary concatenation and four-error decoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.19(1–5)",
      locator := "Ch. 5, Problems, p. 173" }
  ]
  theorems := [Cslib.Code.three_le_finrank_of_orderOf_eq_nine,
    Cslib.Code.exists_roth_quaternary_concatenation,
    Cslib.Code.gmdDecode_normalized_roth_concatenation_eq]
  review := .recorded
  scope := "The extension degree is at least three and GF(64) attains it. The inner code is \
    extended GRS and the concatenation has dimension 21 and distance at least 9. The \
    companion theorem gives a decoder using two GMD thresholds. The separate cases \
    in parts (6–9) remain outside this result."

register_result "roth-concatenated-burst-correction" where
  title := "Burst correction for the three length-fifteen concatenations"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problems 5.20(3), 5.21, and 5.22",
      locator := "Ch. 5, Problems, p. 174" }
  ]
  theorems := [Cslib.Code.exists_decode_concatenated_burst]
  review := .recorded
  scope := "For the three specified inner length and distance choices, the union of two \
    possible burst windows can affect fewer than five blocks sufficiently to support a \
    codeword disagreement. The conclusion is existence of a decoder without a runtime \
    claim."

register_result "roth-linear-code-alternant-representation" where
  title := "A distance-three linear code has an alternant representation"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.23",
      locator := "Ch. 5, Problems, p. 174" }
  ]
  theorems := [Cslib.Code.exists_alternantCode_eq_of_three_le_minDist]
  review := .recorded
  scope := "An extension of degree equal to the redundancy identifies each parity-check column \
    with a field element. The column elements are distinct and nonzero and serve as \
    locators and multipliers."

register_result "roth-alternant-designed-distance-attainment" where
  title := "Alternant multipliers can attain the designed distance exactly"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.28",
      locator := "Ch. 5, Problems, p. 175" }
  ]
  theorems := [Cslib.Code.exists_minDist_alternantCode_eq]
  review := .recorded
  scope := "For distinct locators and a positive designed distance at most the length, one can \
    choose all multipliers nonzero and attain the designed distance."

register_result "roth-alternant-gilbert-varshamov" where
  title := "Alternant multipliers attain the Gilbert–Varshamov bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.29",
      locator := "Ch. 5, Problems, p. 176" }
  ]
  theorems := [Cslib.Code.card_mem_alternantCode_le,
    Cslib.Code.exists_le_minDist_alternantCode_of_ball_card_le,
    Cslib.Code.exists_alternantCode_of_qaryEntropy_le]
  review := .recorded
  scope := "The fixed-word counting bound yields finite-volume and entropy forms. The entropy \
    uses nats, and the finite extension supplies the alphabet sizes."

register_result "roth-normalized-binary-bch-length-twenty-one" where
  title := "The normalized binary BCH code at length twenty-one"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.30",
      locator := "Ch. 5, Problems, p. 176" }
  ]
  theorems := [Cslib.finrank_splittingField_X_pow_21_sub_one]
  corollaries := [Cslib.Code.exists_bchCode_binary_length_twenty_one]
  review := .recorded
  scope := "The binary splitting degree is six. An element of order 21 in GF(64) gives \
    dimension at least eight and minimum distance at least six."

register_result "roth-qary-reed-muller-duality" where
  title := "Duality of q-ary Reed–Muller codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Generalized Reed–Muller duality",
      locator := "Ch. 5, Notes to §5.1, pp. 177–178" }
  ]
  theorems := [Cslib.Code.reedMuller_eq_eval_restrictDegree_inf,
    Cslib.Code.reedMuller_one_eq_reedSolomon,
    Cslib.Code.orthogonal_reedMuller]
  review := .recorded
  scope := "The reduced-polynomial model gives the same evaluations. The one-variable case is \
    full-field Reed–Solomon, and complementing reduced exponent vectors yields the dual \
    formula when the complementary degree is nonnegative."

register_result "roth-alternant-dual-trace-weight-one" where
  title := "A trace condition gives a weight-one alternant dual word"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Weight-one dual word",
      locator := "Ch. 5, Notes to §5.5, p. 181" }
  ]
  theorems := [Cslib.Code.exists_hammingNorm_one_mem_orthogonal_alternantCode]
  review := .recorded
  scope := "The trace of the constant-polynomial evaluation word has weight one when exactly \
    one column multiplier has nonzero trace."
