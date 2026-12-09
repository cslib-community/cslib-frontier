/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private encoding symbols read: `SegmentStepIn`, `encSegmentStepIn`, `SegmentPrefixIn`,
-- `encSegmentPrefixIn`.
import all CslibFrontier.Computability.Geometry.Orthogonal.Subdivision

/-!
# Orthogonal Subdivision Private Encoding Layout Tests

Checks the `enc_structure` wire layouts of the private encoding helpers in
`CslibFrontier.Computability.Geometry.Orthogonal.Subdivision`:
`SegmentStepIn` (`encSegmentStepIn`, purely private flattened right-nested helper) and
`SegmentPrefixIn` (`encSegmentPrefixIn`, bit-for-bit identical to
`encProd encUnary (encProd encPoint encPoint)`).
-/

namespace CslibFrontierTests.Computability.Geometry.Orthogonal.SubdivisionEnc

open Cslib.Orthogonal Turing.MultiTapeTM

example (start stop : Point) (step : ℕ) :
    encSegmentStepIn ⟨start, stop, step⟩ =
      encProd encPoint (encProd encPoint encUnary) (start, (stop, step)) :=
  rfl

example (budget : ℕ) (start stop : Point) :
    encSegmentPrefixIn ⟨budget, start, stop⟩ =
      encProd encUnary (encProd encPoint encPoint) (budget, (start, stop)) :=
  rfl

end CslibFrontierTests.Computability.Geometry.Orthogonal.SubdivisionEnc
