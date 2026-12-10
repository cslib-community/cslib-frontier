/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance
-- of private `enc_structure` declarations against their former tuple layouts.
import all CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime
import all CslibFrontier.Computability.Complexity.Problems.MinCC.NP
import all CslibFrontier.Computability.Complexity.Problems.NCL.HWord.Metadata.PolyTime
import all CslibFrontier.Computability.Complexity.Problems.SharpDNF.KarpLubyMadras.PolyTime

/-!
# Encoding-word regression tests for `CookLevin` and `Problems` internal records

Checked `rfl` equalities verifying that private `enc_structure` encodings agree bit-for-bit
with their former nested `encProd` tuple encodings.
-/

set_option linter.privateModule false
namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing.MultiTapeTM

example (kappa clauseIdx : ℕ) :
    encPassState ⟨kappa, clauseIdx⟩ = encProd encUnary encNat (kappa, clauseIdx) := rfl

example (kappa clauseIdx : ℕ) (word : List Bool) :
    encStretchInput ⟨⟨kappa, clauseIdx⟩, word⟩ =
      encProd (encProd encUnary encNat) (encList encBool) ((kappa, clauseIdx), word) := rfl

end Cslib.Complexity.CookLevin.Quasilinear

namespace CslibFrontierTests.Computability.Complexity.Problems.MinCC.NPEnc

open Cslib.Complexity.MinCC Turing.MultiTapeTM

example (isLeaf flag : Bool) (leftIdx rightIdx : ℕ) (sendBits : List Bool) :
    encProtoNode ⟨isLeaf, flag, leftIdx, rightIdx, sendBits⟩ =
      encProd encBool (encProd encBool (encProd encUnary (encProd encUnary encBits)))
        (isLeaf, (flag, (leftIdx, (rightIdx, sendBits)))) :=
  rfl

example (nodes : List ProtoNode) (row col : ℕ) :
    encStepPar ⟨nodes, row, col⟩ =
      encProd encProtoTable (encProd encUnary encUnary) (nodes, (row, col)) :=
  rfl

example (nodes : List ProtoNode) (fuel row col : ℕ) :
    encEvalProtoIn ⟨nodes, fuel, row, col⟩ =
      encProd encProtoTable (encProd encUnary (encProd encUnary encUnary))
        (nodes, (fuel, (row, col))) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Problems.MinCC.NPEnc

namespace Cslib.Complexity.NCL.HWord.Metadata

open Turing.MultiTapeTM

example {q : ℕ} (p : StatePosition q) :
    encStatePosition q p =
      encProd encUnary (encProd (encWord q) encUnary) (p.length, p.word, p.pos) := rfl

end Cslib.Complexity.NCL.HWord.Metadata

namespace CslibFrontierTests.PolyTimeEnc

open Cslib.Complexity Cslib.Complexity.KarpLubyMadras Cslib.Logic.PL Turing.MultiTapeTM

example (term : Term ℕ) (vars : List ℕ) (word : List Bool) :
    encCtx ⟨term, vars, word⟩ =
      encProd encTerm (encProd (encList encNat) encBits) (term, vars, word) :=
  rfl

end CslibFrontierTests.PolyTimeEnc
