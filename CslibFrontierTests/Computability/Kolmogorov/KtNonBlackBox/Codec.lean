/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Codec

/-!
# Tests for `CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Codec`

Strict `module` checks for bit-packed Nisan–Wigderson reconstruction packing/unpacking,
candidate index recovery, universal program test evaluation, and polynomial-time certificates.
-/

public section

namespace CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.Codec

open Cslib Cslib.Crypto.PRG.NisanWigderson Cslib.Kolmogorov.KtNonBlackBox
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Toy `(1, 1, 1, 2)` block design for concrete codec checks. -/
@[expose] def toyDesign : Design 1 1 1 2 where
  block _ := Finset.univ
  card_block _ := by decide
  card_inter_le _ := by decide

/-- Toy reconstruction at `pos = 1` on `toyDesign`. -/
@[expose] def toyReconstruction : Reconstruction toyDesign where
  pos := ⟨1, by decide⟩
  table _ _ := false
  bit := true
  tail j := False.elim (Nat.not_lt.mpr (Nat.le_of_lt_succ j.val.isLt) j.property)

/-- Exact packed bit length on a `(1, 1, 1, 2)` design with `L = 4` and `pos = 1`. -/
example :
    (packReconstruction toyDesign 4 toyReconstruction ⟨2, by decide⟩).length =
      Nat.clog 2 2 + reconstructionBits toyDesign toyReconstruction.pos + Nat.clog 2 4 :=
  length_packReconstruction toyDesign toyReconstruction ⟨2, by decide⟩

/-- `unpackPos` and `unpackCandidateIndex` recover `pos = 1` and candidate index `k = 2`. -/
example :
    unpackPos 2 (packReconstruction toyDesign 4 toyReconstruction ⟨2, by decide⟩) = 1 ∧
      unpackCandidateIndex 2 4 (allOverlapCoords toyDesign toyReconstruction.pos)
        (packReconstruction toyDesign 4 toyReconstruction ⟨2, by decide⟩) = 2 :=
  ⟨unpackPos_packReconstruction toyDesign toyReconstruction ⟨2, by decide⟩,
    unpackCandidateIndex_packReconstruction toyDesign toyReconstruction ⟨2, by decide⟩⟩

/-- `evalPackedGuess` agrees with `toyReconstruction.guess` on concrete test and input. -/
example (x : Fin 1 → Bool) :
    evalPackedGuess 2 (allOverlapCoords toyDesign toyReconstruction.pos)
        (fun y => y.headD false)
        (packReconstruction toyDesign 4 toyReconstruction ⟨2, by decide⟩) (List.ofFn x) =
      toyReconstruction.guess (fun y => y 0) x :=
  evalPackedGuess_packReconstruction toyReconstruction ⟨2, by decide⟩
    (fun y => y 0) (fun y => y.headD false) (fun y => by simp) x

/-- `boundedBinaryValue_two_pow_bits_reverse` recovers `n = 5` at width `k = 3`. -/
example : BitString.boundedBinaryValue (2 ^ 3) (5 : ℕ).bits.reverse = 5 :=
  boundedBinaryValue_two_pow_bits_reverse (by decide)

/-- Polynomial-time certificates for `unpackCandidateIndex` and `evalProgramTestList`. -/
example :
    ComputableInPolyTime (fun w : List Bool => unpackCandidateIndex 2 4 [] w) encBits encUnary ∧
      ComputableInPolyTime (fun y : List Bool => evalProgramTestList [] 0 y) encBits encBool :=
  ⟨computableInPolyTime_unpackCandidateIndex (const 2) (const 4) (const []) id',
    computableInPolyTime_evalProgramTestList (const []) (const 0) id'⟩

end CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.Codec
