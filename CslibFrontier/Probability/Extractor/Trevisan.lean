/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Extractor.Trevisan.Extractor
public import CslibFrontier.Probability.Extractor.Trevisan.RSHadamard
public import CslibFrontier.Probability.Extractor.Trevisan.WeakDesign

/-!
# Trevisan's seeded randomness extractor via RRV weak designs

This umbrella module re-exports Trevisan's seeded randomness extractor ([Trevisan2001],
[Vadhan2012]) combined with the column-partitioned weak-design construction of Raz, Reingold, and
Vadhan ([RazReingoldVadhan2002], [Vadhan2012]) and explicit Reed–Solomon ∘ Hadamard list-decodable
codes over `Cslib.TrinomialField`:

* `CslibFrontier.Probability.Extractor.Trevisan.WeakDesign`: column-partitioned RRV weak designs
  (`rrvDesignRows`, `rrvWeakDesign`) with overlap and reconstruction-bit bounds
  (`rrvWeakDesign_sum_two_pow_overlap_le`, `rrvWeakDesign_reconstructionBits_le`).
* `CslibFrontier.Probability.Extractor.Trevisan.RSHadamard`: executable `TrinomialField` Horner
  evaluation (`trinomialHorner`) and Reed–Solomon ∘ Hadamard list-decodable codes
  (`rsHadamardBit`, `rsHadamardEncode`, `exists_rsHadamard_listCode`).
* `CslibFrontier.Probability.Extractor.Trevisan.Extractor`: Trevisan's seeded extractor
  (`trevisanExtractor`, `trevisanExtractorBits`, `trevisanExtractorBits_eq`,
  `isExtractor_trevisanExtractor`) and closed-form parameter instantiation
  (`trevisanMinEntReq`, `trevisanRsTrinStep`, `isExtractor_trevisanExtractor_of_params`).

### Relation to `LinearStrongExtractor` and `TrinomialTrevisan`

`CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.LinearStrongExtractor` and
`CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.TrinomialTrevisan` construct
`𝔽₂`-linear *strong* extractors (`IsLinearStrongExtractor`) over `AffineDisperser.Li.WeakDesign`
(`rrvWeakDesignTwo` over `BinaryField w`, and `polyWeakDesign` over primes `p` with
`trinomialRSHadamardCode`). This subsystem serves the canonical `Cslib.Probability.IsExtractor` +
`NisanWigderson.Design` + `ListCode` interface with an unconditional prime-free RRV weak design
(`rrvWeakDesign`) and an executable `List Bool` Horner evaluator (`trinomialHorner`,
`rsHadamardBit`, `trevisanExtractorBits`) proved bit-for-bit equal to `trevisanExtractor` for
uniform polynomial-time machine compilation.

## Main definitions

* `Cslib.Probability.rrvDesignRows`, `Cslib.Probability.rrvWeakDesign`: explicit column-partitioned
  RRV weak design packaged as a `NisanWigderson.Design`.
* `Cslib.Probability.trinomialHorner`, `Cslib.Probability.rsHadamardBit`,
  `Cslib.Probability.rsHadamardEncode`: executable `TrinomialField` Reed–Solomon ∘ Hadamard
  codeword evaluator.
* `Cslib.Probability.trevisanExtractor`, `Cslib.Probability.trevisanExtractorBits`: Trevisan's
  seeded randomness extractor on typed bit strings and raw `List Bool`.

## Main results

* `Cslib.Probability.rrvWeakDesign_sum_two_pow_overlap_le`,
  `Cslib.Probability.rrvWeakDesign_reconstructionBits_le`: RRV weak-design overlap and
  reconstruction-bit bounds.
* `Cslib.Probability.exists_rsHadamard_listCode`: `(1 / 2 - δ, L)`-list-decodability of
  `rsHadamardEncode`.
* `Cslib.Probability.trevisanExtractorBits_eq`: bit-for-bit agreement between
  `trevisanExtractorBits` and `trevisanExtractor`.
* `Cslib.Probability.isExtractor_trevisanExtractor`,
  `Cslib.Probability.isExtractor_trevisanExtractor_of_params`: Trevisan's extractor theorem and its
  closed-form parameter instantiation.

## References

* [R. Raz, O. Reingold, S. Vadhan, *Extracting All the Randomness and Reducing the Error in
  Trevisan's Extractors*][RazReingoldVadhan2002]
* [L. Trevisan, *Extractors and Pseudorandom Generators*][Trevisan2001]
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012]
-/
