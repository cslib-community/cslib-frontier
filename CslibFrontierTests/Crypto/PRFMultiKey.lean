/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey

/-!
# Tests for several independent keys of a pseudorandom function

Concrete key blocks: a six-bit key splits into three two-bit blocks, a block past the end of the
key is empty, and blocks of a word of `t` blocks have the block length. With no channels the
multi-key bound sums over no reductions, so the real and ideal multi-key experiments coincide;
with one channel the bound is a single PRF advantage.
-/

namespace CslibFrontierTests.Crypto.PRFMultiKey

open Cslib Cslib.Crypto

example : keyBlock 2 0 [true, false, false, true, true, true] = [true, false] := by decide
example : keyBlock 2 1 [true, false, false, true, true, true] = [false, true] := by decide
example : keyBlock 2 2 [true, false, false, true, true, true] = [true, true] := by decide
-- A block past the end of the key is empty.
example : keyBlock 2 3 [true, false, false, true, true, true] = [] := by decide

example : (keyBlock 2 1 [true, false, false, true, true, true]).length = 2 :=
  length_keyBlock (t := 3) (by decide) (by decide)

-- Without channels, the real and ideal multi-key experiments are indistinguishable outright.
example {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family)
    (adversary : MultiKeyDistinguisher 0) (n : ℕ) :
    Game.advantage (ProbComp.eval (prfMultiRealGame family 0 adversary n))
      (ProbComp.eval (prfMultiIdealGame 0 adversary n)) = 0 :=
  le_antisymm
    (by simpa using advantage_prfMultiRealGame_prfMultiIdealGame_le hfamily.length_eq adversary n)
    zero_le

-- With one channel, the bound is the advantage of the single hybrid reduction.
example {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family)
    (adversary : MultiKeyDistinguisher 1) (n : ℕ) :
    Game.advantage (ProbComp.eval (prfMultiRealGame family 1 adversary n))
        (ProbComp.eval (prfMultiIdealGame 1 adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (prfMultiReduction family 1 0 adversary) n))
        (ProbComp.eval (prfIdealGame id id (prfMultiReduction family 1 0 adversary) n)) := by
  simpa using advantage_prfMultiRealGame_prfMultiIdealGame_le hfamily.length_eq adversary n

-- Single-port request framing round-trips the channel index and query bits.
example : decodeMultiKeyRequest (encMultiKeyRequest (3, [true, false])) = (3, [true, false]) :=
  decodeMultiKeyRequest_encode _

-- Out-of-range channels and wrong-length queries are both rejected with `[]` in the poly-key games.
example (family : List Bool → List Bool → List Bool) :
    let probe : OracleDistinguisher := fun _ _ => do
      let oob ← ProbOracleComp.query ((), encMultiKeyRequest (2, [true]))
      let short ← ProbOracleComp.query ((), encMultiKeyRequest (0, []))
      let long ← ProbOracleComp.query ((), encMultiKeyRequest (0, [true, false]))
      return oob.isEmpty && short.isEmpty && long.isEmpty
    ProbComp.eval (prfPolyMultiRealGame (fun _ => 1) (fun _ => 2) family probe 2) =
      PMF.pure true ∧
    ProbComp.eval (prfPolyMultiIdealGame (fun _ => 1) (fun _ => 2) (fun _ => 2) probe 2) =
      PMF.pure true := by
  constructor
  · simp only [prfPolyMultiRealGame, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, decodeMultiKeyRequest_encode, pure_bind, prfOracle]
    simp [PMF.map, Function.comp_def]
  · simp only [prfPolyMultiIdealGame, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, decodeMultiKeyRequest_encode, pure_bind, randomFunctionOracle]
    simp [PMF.map, Function.comp_def]

-- With zero channels, the sampled reduction returns `false` on the padding index.
example (family : List Bool → List Bool → List Bool) :
    prfMultiSampledReduction family 2 1 2 0 0 (pure true) = pure false := rfl

-- The table-level bridge applies to indices `j ≥ t` as well as `j < t`.
example {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family)
    (adversary : MultiKeyDistinguisher 2) (n : ℕ) (T : BitString n → BitString n) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
        (fun request : Unit × List Bool => PMF.pure (randomFunctionOracle n T request.2)))
        (prfMultiReduction family 2 5 adversary n []) =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (T x))
        (PRF.multiKeyReduction (PRF.atLevel family n) 5
          ((OracleCodec.withOp (Fin 2) (OracleCodec.bitString n)).adapt (adversary n []))) :=
  interpret_prfMultiReduction_eq_multiKeyReduction hfamily.length_eq 5 n adversary T

-- Poly-key asymptotic security instantiates with a non-constant unary-polytime count `n + 1`.
example {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    Game.Indistinguishable
      (fun a n => ProbComp.eval (prfPolyMultiRealGame id (· + 1) family a n))
      (fun a n => ProbComp.eval (prfPolyMultiIdealGame id id (· + 1) a n))
      (Probability.IsOraclePPT Turing.MultiTapeTM.encBool) :=
  hfamily.multiKey .id' (by fun_prop)

end CslibFrontierTests.Crypto.PRFMultiKey
